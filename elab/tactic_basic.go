package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// The basic tactics (§7.4).

// freshName returns name, with primes added if the scope has it.
func freshName(scope []binding, name string) string {
	if name == "" || name == "_" {
		name = "x"
	}
	for slices.ContainsFunc(scope, func(b binding) bool { return b.name == name }) {
		name += "'"
	}
	return name
}

// introOne introduces the leading parameter of the main goal's target,
// under name, or the target's own name if name is "". It returns the new
// local, or nil if the target has no parameter.
func (e *elab) introOne(st *proofState, name string, pos syntax.Pos) *kernel.Expr {
	g := st.goals[0]
	t := e.target(g)
	if t.Kind() != kernel.KPi && t.Kind() != kernel.KLet {
		t = e.whnf(pos, t)
	}
	var x *kernel.Expr
	switch t.Kind() {
	case kernel.KPi:
		if name == "" {
			name = freshName(g.scope, t.Name())
		}
		x = kernel.NewLocal(name, kernel.BDefault, t.Type())
	case kernel.KLet:
		if name == "" {
			name = freshName(g.scope, t.Name())
		}
		x = kernel.NewLetFVar(name, t.Type(), t.Value())
	default:
		return nil
	}
	scope := append(slices.Clone(g.scope), binding{name: name, fvar: x})
	ng := e.newGoal(kernel.Instantiate(t.Body(), x), scope, pos)
	e.delay(e.goalMeta(g), []*kernel.Expr{x}, ng.mv)
	st.goals[0] = ng
	return x
}

// intro runs intro with patterns (§7.4).
func (e *elab) intro(st *proofState, t *syntax.Intro) {
	if len(t.Patterns) == 0 {
		if e.introOne(st, "", t.Pos()) == nil {
			e.tfail(st, t.Pos(), "nothing to introduce: the target is not a function type")
		}
		for e.introOne(st, "", t.Pos()) != nil {
		}
		return
	}
	for _, p := range t.Patterns {
		e.introPattern(st, p, t.Pos())
	}
}

func (e *elab) introPattern(st *proofState, p syntax.Pattern, pos syntax.Pos) {
	for {
		q, ok := p.(*syntax.ParenPat)
		if !ok {
			break
		}
		p = q.X
	}
	switch p := p.(type) {
	case *syntax.WildPat:
		if e.introOne(st, "_", p.Pos()) == nil {
			e.tfail(st, p.Pos(), "nothing to introduce: the target is not a function type")
		}
		return
	case *syntax.NamePat:
		if len(p.Name.Parts) == 1 && len(p.Args) == 0 && len(p.Implicit) == 0 {
			if e.introOne(st, p.Name.Parts[0].Name, p.Pos()) == nil {
				e.tfail(st, p.Pos(), "nothing to introduce: the target is not a function type")
			}
			return
		}
	case *syntax.AnonPat:
		x := e.introOne(st, freshName(st.goals[0].scope, "h"), p.Pos())
		if x == nil {
			e.tfail(st, p.Pos(), "nothing to introduce: the target is not a function type")
		}
		e.destructLocal(st, x, p.Elems, p.Pos())
		return
	}
	e.tfail(st, p.Pos(), "invalid pattern for intro: use a name, _, or {…}")
}

// destructLocal takes apart the local x of the main goal, of a type with
// one constructor, naming its fields by pats. Extra patterns take the last
// field apart in turn, as anonymous constructors nest (§5.9).
func (e *elab) destructLocal(st *proofState, x *kernel.Expr, pats []syntax.Pattern, pos syntax.Pos) {
	ii, _, _ := e.inductiveOfLocal(st, x, pos)
	if len(ii.Ctors) != 1 {
		e.tfail(st, pos, "cannot take apart %s: its type %s does not have exactly one constructor", x.Name(), e.str(e.instantiate(x.Type())))
	}
	_, fields := e.casesLocal(st, x, pos, func(_ int, k int, def string) string {
		if k < len(pats) {
			if n, ok := patternName(pats[k]); ok {
				return n
			}
		}
		return def
	})
	fs := fields[0]
	if len(pats) > len(fs) && len(fs) > 0 {
		e.destructLocal(st, fs[len(fs)-1], pats[len(fs)-1:], pos)
		return
	}
	for k, p := range pats {
		if k < len(fs) {
			if a, ok := p.(*syntax.AnonPat); ok {
				e.destructLocal(st, fs[k], a.Elems, a.Pos())
			}
		}
	}
}

// patternName returns the name that a pattern binds, if it is a name or
// _.
func patternName(p syntax.Pattern) (string, bool) {
	switch p := p.(type) {
	case *syntax.WildPat:
		return "_", true
	case *syntax.NamePat:
		if len(p.Name.Parts) == 1 && len(p.Args) == 0 && len(p.Implicit) == 0 {
			return p.Name.Parts[0].Name, true
		}
	case *syntax.ParenPat:
		return patternName(p.X)
	}
	return "", false
}

// inductiveOfLocal returns the inductive type of the local x.
func (e *elab) inductiveOfLocal(st *proofState, x *kernel.Expr, pos syntax.Pos) (kernel.InductiveInfo, *kernel.Expr, []*kernel.Expr) {
	ty := e.whnf(pos, x.Type())
	f, args := kernel.AppArgs(ty)
	if f.Kind() == kernel.KConst {
		if d, ok := e.c.env.Lookup(f.ConstName()); ok {
			if ii, ok := d.Inductive(); ok {
				return ii, f, args
			}
		}
	}
	e.tfail(st, pos, "%s is not of an inductive type: %s", x.Name(), e.str(e.instantiate(x.Type())))
	return kernel.InductiveInfo{}, nil, nil
}

// casesLocal splits the main goal by the constructors of the type of the
// local x, which has no indices (T8 adds them). The hypotheses that depend
// on x are reverted, and introduced again in each case. It replaces the
// main goal by one goal per constructor, in order, and returns them with
// their fields. name(c, k, def) names the k-th field of constructor c.
func (e *elab) casesLocal(st *proofState, x *kernel.Expr, pos syntax.Pos, name func(c, k int, def string) string) ([]*goal, [][]*kernel.Expr) {
	g := st.goals[0]
	ii, f, targs := e.inductiveOfLocal(st, x, pos)
	if ii.NumIndices > 0 {
		e.c.unsupported(pos, "case analysis on an inductive family is", "M7")
		panic(bailout{})
	}
	params := targs[:ii.NumParams]
	xi := slices.IndexFunc(g.scope, func(b binding) bool { return b.fvar == x })
	if xi < 0 {
		e.tfail(st, pos, "%s is not in the context", x.Name())
	}
	// The hypotheses after x that depend on it, directly or not.
	ids := map[uint64]bool{x.ID(): true}
	var deps []binding
	var kept []binding
	for i, b := range g.scope {
		if i > xi && mentionsAny(e.instantiate(b.fvar.Type()), ids) {
			ids[b.fvar.ID()] = true
			deps = append(deps, b)
		} else if i != xi {
			kept = append(kept, b)
		}
	}
	depVars := make([]*kernel.Expr, len(deps))
	for i, b := range deps {
		depVars[i] = b.fvar
	}
	target := e.target(g)
	// The motive: λ(y). Π(deps[x := y]). target[x := y].
	y := kernel.NewLocal(x.Name(), kernel.BDefault, e.instantiate(x.Type()))
	body := e.replace(kernel.PiOver(depVars, target), []*kernel.Expr{x}, []*kernel.Expr{y})
	motive := kernel.LamOver([]*kernel.Expr{y}, body)
	level := e.sortOf(&syntax.Name{}, body)
	casesName := f.ConstName().Append("CasesOn")
	cd, ok := e.c.env.Lookup(casesName)
	if !ok {
		e.tfail(st, pos, "%s has no CasesOn", e.str(f))
	}
	d, _ := e.c.env.Lookup(f.ConstName())
	ls := f.Levels()
	if len(cd.LevelParams()) > len(d.LevelParams()) {
		ls = append([]*kernel.Level{level}, ls...)
	} else if !kernel.LevelEquiv(e.instLevel(level), kernel.LZero()) {
		e.tfail(st, pos, "cannot take apart a proof of %s to produce a value of type %s: a proof of a proposition (Prop) can only produce proofs (§8.4)",
			e.str(e.instantiate(x.Type())), e.str(target))
	}
	var goals []*goal
	var allFields [][]*kernel.Expr
	var minors []*kernel.Expr
	for ci, c := range ii.Ctors {
		ct := instantiatePis(e.typeOfConst(kernel.Const(c, f.Levels()...)), params)
		fields0, _ := open(ct, -1)
		scope := slices.Clone(kept)
		fields := make([]*kernel.Expr, len(fields0))
		for k, fl := range fields0 {
			n := freshName(scope, name(ci, k, fl.Name()))
			fields[k] = kernel.NewLocal(n, fl.Info(), replace(fl.Type(), fields0[:k], fields[:k]))
			scope = append(scope, binding{name: n, fvar: fields[k]})
		}
		ctorApp := kernel.App(kernel.Const(c, f.Levels()...), append(slices.Clone(params), fields...)...)
		from, to := []*kernel.Expr{x}, []*kernel.Expr{ctorApp}
		var newDeps []*kernel.Expr
		for _, b := range deps {
			nd := kernel.NewLocal(b.name, b.fvar.Info(), e.replace(e.instantiate(b.fvar.Type()), from, to))
			from, to = append(from, b.fvar), append(to, nd)
			newDeps = append(newDeps, nd)
			scope = append(scope, binding{name: b.name, fvar: nd})
		}
		ng := e.newGoal(e.replace(target, from, to), scope, pos)
		minorTy := kernel.PiOver(append(slices.Clone(fields), newDeps...), e.replace(target, from, to))
		minor := e.addMeta(minorTy, ctxOf(kept), pos, "minor", "a case")
		e.delay(e.metaOf(minor), append(slices.Clone(fields), newDeps...), ng.mv)
		minors = append(minors, minor)
		goals = append(goals, ng)
		allFields = append(allFields, fields)
	}
	t := kernel.App(kernel.Const(casesName, ls...), append(append(slices.Clone(params), motive), x)...)
	t = kernel.App(kernel.App(t, minors...), depVars...)
	e.assign(e.goalMeta(g), t)
	st.goals = append(goals, st.goals[1:]...)
	return goals, allFields
}

func ctxOf(scope []binding) []*kernel.Expr {
	out := make([]*kernel.Expr, len(scope))
	for i, b := range scope {
		out[i] = b.fvar
	}
	return out
}

// applyTerm runs apply (§7.4): f's type, after some arguments, matches
// the target. The explicit arguments that unification leaves become goals.
func (e *elab) applyTerm(st *proofState, x syntax.Expr) {
	g := st.goals[0]
	var f, ty *kernel.Expr
	e.inGoal(g, func() {
		f, ty = e.elab(x, nil)
	})
	e.applyExpr(st, f, ty, x.Pos())
}

// applyExpr is apply with the term f of type ty.
func (e *elab) applyExpr(st *proofState, f, ty *kernel.Expr, pos syntax.Pos) {
	g := st.goals[0]
	target := e.target(g)
	x := &syntax.Name{Span: syntax.Span{From: pos, To: pos}}
	var args []*kernel.Expr
	var infos []kernel.BinderInfo
	for {
		if e.unify(x.Pos(), ty, target) {
			break
		}
		ty = e.whnf(x.Pos(), ty)
		if ty.Kind() != kernel.KPi {
			e.tfail(st, x.Pos(), "cannot apply %s: its type does not end in %s", e.str(e.instantiate(f)), e.str(target))
		}
		var a *kernel.Expr
		e.inGoal(g, func() {
			a = e.newMeta(ty.Type(), x.Pos(), ty.Name(), "the argument "+ty.Name())
		})
		args, infos = append(args, a), append(infos, ty.Info())
		f = kernel.App(f, a)
		ty = kernel.Instantiate(ty.Body(), a)
	}
	e.inGoal(g, func() { e.resume(false) })
	var goals []*goal
	for i, a := range args {
		m := e.metaOf(a)
		if e.metaValue(m) != nil {
			continue
		}
		if infos[i] != kernel.BDefault {
			e.tfail(st, x.Pos(), "cannot apply %s: cannot infer %s", e.str(e.instantiate(f)), m.what)
		}
		m.goal = true
		goals = append(goals, &goal{mv: a, scope: slices.Clone(g.scope)})
	}
	e.assign(e.goalMeta(g), e.instantiate(f))
	st.goals = append(goals, st.goals[1:]...)
}

// assumption closes the main goal with a hypothesis of its type.
func (e *elab) assumption(st *proofState, pos syntax.Pos) bool {
	g := st.goals[0]
	target := e.target(g)
	for i := len(g.scope) - 1; i >= 0; i-- {
		h := g.scope[i].fvar
		if e.unify(pos, h.Type(), target) {
			e.close(st, h)
			return true
		}
	}
	return false
}

// replaceGoal replaces the main goal by one with the target t, in the same
// context. The old goal is the new one.
func (e *elab) replaceGoal(st *proofState, t *kernel.Expr, pos syntax.Pos) {
	g := st.goals[0]
	ng := e.newGoal(t, g.scope, pos)
	e.assign(e.goalMeta(g), ng.mv)
	st.goals[0] = ng
}

// exfalso replaces the target by False.
func (e *elab) exfalso(st *proofState, pos syntax.Pos) {
	g := st.goals[0]
	target := e.target(g)
	l := e.sortOf(&syntax.Name{}, target)
	ng := e.newGoal(preludeConst("False"), g.scope, pos)
	h := kernel.NewLocal("h", kernel.BDefault, preludeConst("False"))
	motive := kernel.LamOver([]*kernel.Expr{h}, target)
	e.assign(e.goalMeta(g), kernel.App(preludeConst("False.Rec", l), motive, ng.mv))
	st.goals[0] = ng
}

// show replaces the target by a definitionally equal one.
func (e *elab) show(st *proofState, x syntax.Expr) {
	g := st.goals[0]
	target := e.target(g)
	var t *kernel.Expr
	e.inGoal(g, func() { t, _ = e.typ(x) })
	if !e.unify(x.Pos(), t, target) {
		e.tfail(st, x.Pos(), "%s and the target %s are not definitionally equal", e.str(e.instantiate(t)), e.str(target))
	}
	e.replaceGoal(st, e.instantiate(t), x.Pos())
}

// rfl closes a == b or a <-> b, where a and b are definitionally equal.
func (e *elab) rfl(st *proofState, pos syntax.Pos) bool {
	g := st.goals[0]
	target := e.target(g)
	for range 2 {
		f, args := kernel.AppArgs(target)
		switch {
		case isPrelude(f, "Eq") && len(args) == 3:
			if !e.unify(pos, args[1], args[2]) {
				e.tfail(st, pos, "rfl: %s and %s are not definitionally equal", e.str(e.instantiate(args[1])), e.str(e.instantiate(args[2])))
			}
			e.close(st, kernel.App(preludeConst("Eq.Refl", f.Levels()...), args[0], args[1]))
			return true
		case isPrelude(f, "Iff") && len(args) == 2:
			if !e.unify(pos, args[0], args[1]) {
				e.tfail(st, pos, "rfl: %s and %s are not definitionally equal", e.str(e.instantiate(args[0])), e.str(e.instantiate(args[1])))
			}
			h := kernel.NewLocal("h", kernel.BDefault, args[0])
			id := kernel.LamOver([]*kernel.Expr{h}, h)
			e.close(st, kernel.App(preludeConst("Iff.Mk"), args[0], args[1], id, id))
			return true
		}
		target = e.whnf(pos, target)
	}
	return false
}

func isPrelude(f *kernel.Expr, name string) bool {
	return f.Kind() == kernel.KConst && f.ConstName() == kernel.MkName(preludePath, splitName(name)...)
}

// revert moves the named locals, and the hypotheses that depend on them,
// back into the target.
func (e *elab) revert(st *proofState, t *syntax.Revert) {
	g := st.goals[0]
	ids := map[uint64]bool{}
	for _, id := range t.Names {
		i := slices.IndexFunc(g.scope, func(b binding) bool { return b.name == id.Name })
		if i < 0 {
			e.tfail(st, id.Pos(), "%s is not in the context", id.Name)
		}
		// The last binding of that name is the visible one.
		for j := len(g.scope) - 1; j >= 0; j-- {
			if g.scope[j].name == id.Name {
				ids[g.scope[j].fvar.ID()] = true
				break
			}
		}
	}
	var kept []binding
	var reverted []*kernel.Expr
	for _, b := range g.scope {
		if ids[b.fvar.ID()] || mentionsAny(e.instantiate(b.fvar.Type()), ids) {
			ids[b.fvar.ID()] = true
			reverted = append(reverted, b.fvar)
		} else {
			kept = append(kept, b)
		}
	}
	nt := e.piOver(reverted, e.target(g))
	ng := e.newGoal(nt, kept, t.Pos())
	var args []*kernel.Expr
	for _, x := range reverted {
		if x.Value() == nil {
			args = append(args, x)
		}
	}
	e.assign(e.goalMeta(g), kernel.App(ng.mv, args...))
	st.goals[0] = ng
}

// localTactic runs a local definition as a tactic (§7.3). A proof adds a
// hypothesis, whose value is forgotten; another term adds a let. Several
// names with one value destructure it.
func (e *elab) localTactic(st *proofState, d syntax.LocalDecl) {
	g := st.goals[0]
	var names []*syntax.Ident
	var values []syntax.Expr
	var tyx syntax.Expr
	switch d := d.(type) {
	case *syntax.Define:
		names, values = d.Names, d.Values
	case *syntax.VarDef:
		names, values, tyx = d.Names, d.Values, d.Type
	}
	destruct := len(names) > 1 && len(values) == 1
	if !destruct && len(values) != len(names) {
		e.tfail(st, d.Pos(), "%d names but %d values", len(names), len(values))
	}
	vals := make([]*kernel.Expr, len(values))
	tys := make([]*kernel.Expr, len(values))
	e.inGoal(g, func() {
		var ty *kernel.Expr
		if tyx != nil {
			ty, _ = e.typ(tyx)
		}
		for i, v := range values {
			if ty != nil {
				vals[i], tys[i] = e.check(v, ty), ty
			} else {
				vals[i], tys[i] = e.elab(v, nil)
			}
		}
		e.resume(false)
	})
	if destruct {
		x := e.have(st, "_", e.instantiate(tys[0]), e.instantiate(vals[0]), d.Pos())
		var pats []syntax.Pattern
		for _, id := range names {
			pats = append(pats, &syntax.NamePat{Span: syntax.Span{From: id.Pos(), To: id.End()}, Name: &syntax.Path{Parts: []*syntax.Ident{id}}})
		}
		e.destructLocal(st, x, pats, d.Pos())
		return
	}
	for i, id := range names {
		e.have(st, id.Name, e.instantiate(tys[i]), e.instantiate(vals[i]), id.Pos())
	}
}

// have adds a local name: ty := val to the main goal: a hypothesis if ty
// is a proposition, a let otherwise. It returns the local.
func (e *elab) have(st *proofState, name string, ty, val *kernel.Expr, pos syntax.Pos) *kernel.Expr {
	g := st.goals[0]
	target := e.target(g)
	var x *kernel.Expr
	if e.isProp(&syntax.Name{}, ty) {
		x = kernel.NewLocal(name, kernel.BDefault, ty)
	} else {
		x = kernel.NewLetFVar(name, ty, val)
	}
	ng := e.newGoal(target, append(slices.Clone(g.scope), binding{name: name, fvar: x}), pos)
	if x.Value() != nil {
		e.delay(e.goalMeta(g), []*kernel.Expr{x}, ng.mv)
	} else {
		m := e.addMeta(kernel.PiOver([]*kernel.Expr{x}, target), ctxOf(g.scope), pos, "have", "a hypothesis")
		e.delay(e.metaOf(m), []*kernel.Expr{x}, ng.mv)
		e.assign(e.goalMeta(g), kernel.App(m, val))
	}
	st.goals[0] = ng
	return x
}
