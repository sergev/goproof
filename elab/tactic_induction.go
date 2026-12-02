package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// induction runs induction x (§7.5), through T.Rec: each case has the
// constructor's fields, and an induction hypothesis for each recursive
// field. The indices of x's type must be variables; they, the hypotheses
// that depend on x, and the names after generalizing are generalized.
func (e *elab) induction(st *proofState, t *syntax.Induction) {
	if t.Using != nil {
		e.inductionUsing(st, t)
		return
	}
	g := st.goals[0]
	pos := t.Var.Pos()
	x := lookupScope(g.scope, t.Var.Name)
	if x == nil {
		e.tfail(st, pos, "%s is not in the context", t.Var.Name)
	}
	xty := e.whnf(pos, x.Type())
	ii, f, targs, ok := e.inductiveOf(pos, xty)
	if !ok {
		e.tfail(st, pos, "induction: the type %s of %s is not an inductive type", e.str(e.instantiate(x.Type())), x.Name())
	}
	params, idx := targs[:ii.NumParams], targs[ii.NumParams:]
	for k, i := range idx {
		if i.Kind() != kernel.KFVar || i.Value() != nil || e.metaOf(i) != nil || slices.Contains(idx[:k], i) || i == x ||
			slices.ContainsFunc(params, func(p *kernel.Expr) bool { return mentionsAny(p, map[uint64]bool{i.ID(): true}) }) {
			e.tfail(st, pos, "induction: the indices of the type %s of %s must be distinct variables", e.str(xty), x.Name())
		}
	}
	// What is generalized: the indices and x, then the reverted
	// hypotheses: those named, and those that depend on what is
	// generalized.
	ids := map[uint64]bool{x.ID(): true}
	for _, i := range idx {
		ids[i.ID()] = true
	}
	named := map[uint64]bool{}
	for _, id := range t.Generalizing {
		v := lookupScope(g.scope, id.Name)
		if v == nil {
			e.tfail(st, id.Pos(), "%s is not in the context", id.Name)
		}
		if ids[v.ID()] {
			e.tfail(st, id.Pos(), "cannot generalize %s: induction is on it", id.Name)
		}
		named[v.ID()] = true
	}
	var kept, reverted []binding
	dep := map[uint64]bool{}
	for k, v := range ids {
		dep[k] = v
	}
	for _, b := range g.scope {
		if ids[b.fvar.ID()] {
			continue
		}
		if named[b.fvar.ID()] || mentionsAny(e.instantiate(b.fvar.Type()), dep) {
			dep[b.fvar.ID()] = true
			reverted = append(reverted, b)
		} else {
			kept = append(kept, b)
		}
	}
	revVars := make([]*kernel.Expr, len(reverted))
	for i, b := range reverted {
		revVars[i] = b.fvar
	}
	target := e.target(g)
	body := e.piOver(revVars, target) // Π(reverted). target, over idx and x

	// The eliminator, its motives, and its minor premises.
	u := e.sortOf(t.Var, body)
	rn := f.ConstName().Append("Rec")
	rd, ok := e.c.env.Lookup(rn)
	if !ok {
		e.tfail(st, pos, "induction: %s has no eliminator", e.str(f))
	}
	ri, _ := rd.Rec()
	d, _ := e.c.env.Lookup(f.ConstName())
	rls := f.Levels()
	if len(rd.LevelParams()) > len(d.LevelParams()) {
		rls = append([]*kernel.Level{u}, rls...)
	} else if !kernel.LevelEquiv(e.instLevel(u), kernel.LZero()) {
		e.tfail(st, pos, "cannot take apart a proof of %s to produce a value of type %s: a proof of a proposition (Prop) can only produce proofs (§8.4)",
			e.str(xty), e.str(target))
	}
	ty := instantiatePis(kernel.InstantiateLevelParams(rd.Type(), rd.LevelParams(), rls), params)
	args := slices.Clone(params)
	j := slices.Index(ii.All, f.ConstName())
	for k := range ri.NumMotives {
		bs, _ := open(ty.Type(), -1)
		var m *kernel.Expr
		if k == j {
			m = kernel.LamOver(bs, e.replace(body, append(slices.Clone(idx), x), bs))
		} else {
			m = kernel.LamOver(bs, trivialType(u))
		}
		args = append(args, m)
		ty = kernel.Instantiate(ty.Body(), m)
	}
	var clauses []*inductionClause
	for _, tn := range ii.All {
		td, _ := e.c.env.Lookup(tn)
		tii, _ := td.Inductive()
		for _, c := range tii.Ctors {
			cd, _ := e.c.env.Lookup(c)
			ci, _ := cd.Ctor()
			if tn != f.ConstName() {
				fs, rest := open(ty.Type(), ci.NumFields)
				hs, _ := open(rest, -1)
				m := kernel.LamOver(append(fs, hs...), trivialValue(u))
				args = append(args, m)
				ty = kernel.Instantiate(ty.Body(), m)
				continue
			}
			nb := 0
			for b := ty.Type(); b.Kind() == kernel.KPi; b = b.Body() {
				nb++
			}
			cl := &inductionClause{ctor: c, minorTy: betaAll(ty.Type()), nf: ci.NumFields, nb: nb}
			clauses = append(clauses, cl)
			h := e.addMeta(cl.minorTy, ctxOf(kept), pos, "case", "a case")
			cl.minor = h
			args = append(args, h)
			ty = kernel.Instantiate(ty.Body(), h)
		}
	}
	proof := kernel.App(kernel.Const(rn, rls...), append(append(args, idx...), x)...)
	var revArgs []*kernel.Expr
	for _, v := range revVars {
		if v.Value() == nil {
			revArgs = append(revArgs, v)
		}
	}
	e.assign(e.goalMeta(g), kernel.App(proof, revArgs...))

	e.inductionCases(st, t, clauses, kept, reverted, "a constructor of "+e.str(f))
}

// inductionCases makes the goals of induction's clauses, named by the
// case block or by default, and runs the block's tactics on them. what
// describes the names a clause may have, for errors.
func (e *elab) inductionCases(st *proofState, t *syntax.Induction, clauses []*inductionClause, kept, reverted []binding, what string) {
	pos := t.Var.Pos()
	byCtor := map[kernel.Name]*inductionClause{}
	for _, cl := range clauses {
		byCtor[cl.ctor] = cl
	}
	var def *syntax.DefaultCase
	if t.Block != nil {
		for _, tc := range t.Block.Cases {
			switch tc := tc.(type) {
			case *syntax.CtorCase:
				var cl *inductionClause
				for _, c := range clauses {
					if c.ctor.Last() == tc.Ctor.Name {
						cl = c
					}
				}
				if cl == nil {
					e.tfail(st, tc.Ctor.Pos(), "%s is not %s", tc.Ctor.Name, what)
				}
				if cl.written != nil {
					e.tfail(st, tc.Ctor.Pos(), "duplicate case %s", tc.Ctor.Name)
				}
				cl.written = tc
			case *syntax.DefaultCase:
				if def != nil {
					e.tfail(st, tc.Pos(), "duplicate default case")
				}
				def = tc
			}
		}
		for _, cl := range clauses {
			if cl.written == nil && def == nil {
				e.tfail(st, t.Pos(), "missing case %s", cl.ctor.Last())
			}
		}
	}
	var goals []*goal
	for _, cl := range clauses {
		var names []*syntax.Ident
		if cl.written != nil {
			names = cl.written.Names
		}
		ng := e.inductionGoal(st, cl, kept, reverted, names, pos)
		cl.goal = ng
		goals = append(goals, ng)
	}
	st.goals = append(goals, st.goals[1:]...)
	if t.Block == nil {
		return
	}
	for _, cl := range clauses {
		tactics, p, span := []syntax.Tactic(nil), t.Pos(), syntax.Span{}
		if cl.written != nil {
			tactics, p, span = cl.written.Body, cl.written.Ctor.Pos(), syntax.Span{From: cl.written.Pos(), To: cl.written.End()}
		} else {
			tactics, p, span = def.Body, def.Pos(), syntax.Span{From: def.Pos(), To: def.End()}
		}
		i := slices.Index(st.goals, cl.goal)
		st.goals = slices.Delete(st.goals, i, i+1)
		sub := &proofState{goals: []*goal{cl.goal}}
		e.runRecorded(span, sub, tactics)
		if len(sub.goals) > 0 {
			d := e.c.errorf(p, "unsolved goals in case %s", cl.ctor.Last())
			e.noteGoals(d, p, sub.goals)
			panic(bailout{})
		}
	}

}

// inductionClause is a case of induction.
type inductionClause struct {
	ctor    kernel.Name
	nf      int          // the number of fields
	nb      int          // the number of fields and induction hypotheses
	minorTy *kernel.Expr // Π(fields, ihs). motive(…)
	minor   *kernel.Expr // its metavariable
	written *syntax.CtorCase
	goal    *goal
}

// inductionGoal makes the goal of a case: the fields and the induction
// hypotheses, named by names, then the reverted hypotheses again.
func (e *elab) inductionGoal(st *proofState, cl *inductionClause, kept, reverted []binding, names []*syntax.Ident, pos syntax.Pos) *goal {
	scope := slices.Clone(kept)
	t := cl.minorTy
	var xs []*kernel.Expr
	k, explicit := 0, 0
	nameAt := func(def string) string {
		if explicit < len(names) {
			return names[explicit].Name
		}
		return freshName(scope, def)
	}
	for range cl.nb {
		def := t.Name()
		n := def
		if k >= cl.nf {
			n = nameAt("ih")
			explicit++
		} else if t.Info() == kernel.BDefault {
			n = nameAt(def)
			explicit++
		} else {
			n = freshName(scope, def)
		}
		x := kernel.NewLocal(n, kernel.BDefault, t.Type())
		xs = append(xs, x)
		scope = append(scope, binding{name: n, fvar: x})
		t = betaAll(kernel.Instantiate(t.Body(), x))
		k++
	}
	if explicit < len(names) {
		e.tfail(st, names[explicit].Pos(), "case %s names %d variables, but has %d", cl.ctor.Last(), len(names), explicit)
	}
	ng := e.newGoal(t, scope, pos)
	e.delay(e.metaOf(cl.minor), xs, ng.mv)
	sub := &proofState{goals: []*goal{ng}}
	for _, b := range reverted {
		e.introOne(sub, b.name, pos)
	}
	return sub.goals[0]
}

// lookupScope returns the local named name, the last one.
func lookupScope(scope []binding, name string) *kernel.Expr {
	for i := len(scope) - 1; i >= 0; i-- {
		if scope[i].name == name {
			return scope[i].fvar
		}
	}
	return nil
}

// trivialType is PUnit in Sort(u), or True in Prop.
func trivialType(u *kernel.Level) *kernel.Expr {
	if kernel.LevelEquiv(u, kernel.LZero()) {
		return preludeConst("True")
	}
	return preludeConst("PUnit", u)
}

func trivialValue(u *kernel.Level) *kernel.Expr {
	if kernel.LevelEquiv(u, kernel.LZero()) {
		return preludeConst("True.Intro")
	}
	return preludeConst("PUnit.Mk", u)
}

// betaAll reduces the β-redexes of t.
func betaAll(t *kernel.Expr) *kernel.Expr {
	switch t.Kind() {
	case kernel.KApp:
		f, args := kernel.AppArgs(t)
		f = betaAll(f)
		for i, a := range args {
			args[i] = betaAll(a)
		}
		if f.Kind() == kernel.KLam {
			return betaAll(headBeta(f, args))
		}
		return kernel.App(f, args...)
	case kernel.KLam:
		return kernel.Lam(t.Name(), t.Info(), betaAll(t.Type()), betaAll(t.Body()))
	case kernel.KPi:
		return kernel.Pi(t.Name(), t.Info(), betaAll(t.Type()), betaAll(t.Body()))
	case kernel.KLet:
		return kernel.Let(t.Name(), betaAll(t.Type()), betaAll(t.Value()), betaAll(t.Body()))
	case kernel.KProj:
		return kernel.Proj(t.ConstName(), t.Index(), betaAll(t.Arg()))
	}
	return t
}

// inductionUsing runs induction x using r (§7.5): r's type ends in
// motive(x'), for parameters motive and x'; its other explicit
// parameters are the cases.
func (e *elab) inductionUsing(st *proofState, t *syntax.Induction) {
	g := st.goals[0]
	pos := t.Var.Pos()
	x := lookupScope(g.scope, t.Var.Name)
	if x == nil || x.Value() != nil {
		e.tfail(st, pos, "%s is not a variable of the context", t.Var.Name)
	}
	// The named hypotheses, and those that depend on x, are generalized.
	ids := map[uint64]bool{x.ID(): true}
	named := map[uint64]bool{}
	for _, id := range t.Generalizing {
		v := lookupScope(g.scope, id.Name)
		if v == nil {
			e.tfail(st, id.Pos(), "%s is not in the context", id.Name)
		}
		if v == x {
			e.tfail(st, id.Pos(), "cannot generalize %s: induction is on it", id.Name)
		}
		named[v.ID()] = true
	}
	var kept, reverted []binding
	for _, b := range g.scope {
		switch {
		case b.fvar == x:
		case named[b.fvar.ID()] || e.dependsOn(b.fvar, ids):
			ids[b.fvar.ID()] = true
			reverted = append(reverted, b)
		default:
			kept = append(kept, b)
		}
	}
	revVars := make([]*kernel.Expr, len(reverted))
	for i, b := range reverted {
		revVars[i] = b.fvar
	}
	body := e.piOver(revVars, e.target(g))

	// The eliminator, applied to a metavariable for each parameter.
	var r, ty *kernel.Expr
	e.inGoal(g, func() {
		r, ty = e.elab(t.Using, nil)
		e.resume(false)
	})
	rpos := t.Using.Pos()
	bad := func() {
		e.tfail(st, rpos, "induction using: the type of %s does not end in motive(x), for parameters motive and x", e.str(e.instantiate(r)))
	}
	type param struct {
		m    *kernel.Expr
		name string
		info kernel.BinderInfo
	}
	var ps []param
	ty = e.instantiate(ty)
	e.inGoal(g, func() {
		for {
			if ty.Kind() != kernel.KPi {
				if w := e.whnf(rpos, ty); w.Kind() == kernel.KPi {
					ty = w
				} else {
					break
				}
			}
			m := e.newMeta(e.instantiate(ty.Type()), rpos, ty.Name(), "the argument "+ty.Name()+" of the eliminator")
			ps = append(ps, param{m, ty.Name(), ty.Info()})
			ty = kernel.Instantiate(ty.Body(), m)
		}
	})
	index := func(m *kernel.Expr) int {
		return slices.IndexFunc(ps, func(p param) bool { return p.m == m })
	}
	// The motive is a metavariable: of a parameter, or of an implicit
	// argument that elaborating r inserted.
	hd, rargs := kernel.AppArgs(e.instantiate(ty))
	if e.metaOf(hd) == nil || len(rargs) != 1 || index(rargs[0]) < 0 {
		bad()
	}
	ji := index(rargs[0])
	major := ps[ji].m
	if !e.unify(rpos, e.instantiate(major.Type()), e.instantiate(x.Type())) {
		e.tfail(st, rpos, "induction using: the major premise of %s has type %s, but %s has type %s",
			e.str(e.instantiate(r)), e.str(e.instantiate(major.Type())), x.Name(), e.str(e.instantiate(x.Type())))
	}
	e.assign(e.metaOf(major), x)
	if !e.unify(rpos, hd, e.lamOver([]*kernel.Expr{x}, body)) {
		e.tfail(st, rpos, "induction using: the motive of %s cannot be %s", e.str(e.instantiate(r)), e.str(e.lamOver([]*kernel.Expr{x}, body)))
	}
	var clauses []*inductionClause
	for k, p := range ps {
		if p.m == hd || k == ji || p.info != kernel.BDefault {
			continue
		}
		mty := betaAll(e.instantiate(p.m.Type()))
		nb := piDepth(mty)
		clauses = append(clauses, &inductionClause{ctor: kernel.MkName("", p.name), minorTy: mty, nf: nb, nb: nb, minor: p.m})
	}
	for _, p := range ps {
		if e.instantiate(p.m) == p.m && !slices.ContainsFunc(clauses, func(cl *inductionClause) bool { return cl.minor == p.m }) {
			e.tfail(st, rpos, "induction using: cannot infer the argument %s of %s", p.name, e.str(e.instantiate(r)))
		}
	}
	args := make([]*kernel.Expr, len(ps))
	for k, p := range ps {
		args[k] = p.m
	}
	var revArgs []*kernel.Expr
	for _, v := range revVars {
		if v.Value() == nil {
			revArgs = append(revArgs, v)
		}
	}
	e.assign(e.goalMeta(g), kernel.App(kernel.App(r, args...), revArgs...))
	e.inductionCases(st, t, clauses, kept, reverted, "a case of "+e.str(e.instantiate(r)))
}
