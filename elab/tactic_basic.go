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
// one constructor, by the anonymous pattern {pats} (§5.9), as a one-case
// switch.
func (e *elab) destructLocal(st *proofState, x *kernel.Expr, pats []syntax.Pattern, pos syntax.Pos) {
	ty := e.instantiate(x.Type())
	ii, _, _, ok := e.inductiveOf(pos, ty)
	if !ok || len(ii.Ctors) != 1 {
		e.tfail(st, pos, "cannot take apart %s: its type %s does not have exactly one constructor", x.Name(), e.str(ty))
	}
	span := syntax.Span{From: pos, To: pos}
	sw := &syntax.SwitchCase{Span: span, Alts: []*syntax.PatternRow{{Patterns: []syntax.Pattern{&syntax.AnonPat{Span: span, Elems: pats}}}}}
	e.splitGoal(st, pos, x, ty, []*caseClause{{sw: sw, ctor: ii.Ctors[0], explicit: true, pos: pos, end: pos}})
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

func ctxOf(scope []binding) []*kernel.Expr {
	out := make([]*kernel.Expr, len(scope))
	for i, b := range scope {
		out[i] = b.fvar
	}
	return out
}

// applyTerm runs apply (§7.4): f's type, after some arguments, matches
// the target. The explicit arguments that unification leaves become goals,
// then the holes _ of x that it leaves.
func (e *elab) applyTerm(st *proofState, x syntax.Expr) {
	g := st.goals[0]
	n := len(e.mctx.order)
	var f, ty *kernel.Expr
	e.inGoal(g, func() {
		f, ty = e.elab(x, nil)
	})
	rest := len(st.goals) - 1
	e.applyExpr(st, f, ty, x.Pos())
	var holes []*goal
	for _, m := range e.mctx.order[n:] {
		if m.what == "the hole" && !m.goal && e.metaValue(m) == nil {
			m.goal = true
			holes = append(holes, &goal{mv: m.fvar, scope: slices.Clone(g.scope)})
		}
	}
	st.goals = slices.Insert(st.goals, len(st.goals)-rest, holes...)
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
			a = e.implicitMeta(ty, x.Pos(), f)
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

// symmLemma returns Eq.Symm for a target a == b, NeSymm for a != b, or
// "".
func (e *elab) symmLemma(t *kernel.Expr) string {
	lemma := "Eq.Symm"
	if f, args := kernel.AppArgs(t); isPrelude(f, "Not") && len(args) == 1 {
		t, lemma = args[0], "NeSymm"
	} else if t.Kind() == kernel.KPi && isPrelude(t.Body(), "False") {
		t, lemma = t.Type(), "NeSymm"
	}
	if f, _ := kernel.AppArgs(t); !isPrelude(f, "Eq") {
		return ""
	}
	return lemma
}

// assumptionSymm closes a target a == b or a != b with a hypothesis
// b == a or b != a, through Eq.Symm or NeSymm.
func (e *elab) assumptionSymm(st *proofState, pos syntax.Pos) bool {
	lemma := e.symmLemma(e.instantiate(e.target(st.goals[0])))
	if lemma == "" {
		return false
	}
	name := kernel.MkName(preludePath, splitName(lemma)...)
	d, _ := e.c.env.Lookup(name)
	var ls []*kernel.Level
	for _, p := range d.LevelParams() {
		ls = append(ls, e.newLevelMeta(pos, p, "a level of "+lemma))
	}
	c := kernel.Const(name, ls...)
	e.applyExpr(st, c, e.typeOfConst(c), pos)
	return e.assumption(st, pos)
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
	e.revertLocals(st, ids, t.Pos())
}

// revertLocals moves the locals of the main goal in ids, and those that
// depend on them, back into the target, and returns their bindings in
// order. ids gains the dependents.
func (e *elab) revertLocals(st *proofState, ids map[uint64]bool, pos syntax.Pos) []binding {
	g := st.goals[0]
	var kept, reverted []binding
	for _, b := range g.scope {
		if ids[b.fvar.ID()] || mentionsAny(e.instantiate(b.fvar.Type()), ids) ||
			b.fvar.Value() != nil && mentionsAny(e.instantiate(b.fvar.Value()), ids) {
			ids[b.fvar.ID()] = true
			reverted = append(reverted, b)
		} else {
			kept = append(kept, b)
		}
	}
	xs := make([]*kernel.Expr, len(reverted))
	for i, b := range reverted {
		xs[i] = b.fvar
	}
	nt := e.piOver(xs, e.target(g))
	ng := e.newGoal(nt, kept, pos)
	var args []*kernel.Expr
	for _, x := range xs {
		if x.Value() == nil {
			args = append(args, x)
		}
	}
	e.assign(e.goalMeta(g), kernel.App(ng.mv, args...))
	st.goals[0] = ng
	return reverted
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
	rest := false
	if d, ok := d.(*syntax.Define); ok && d.Rest.IsValid() {
		rest = true
		if len(values) != 1 {
			e.tfail(st, d.Rest, "... takes apart one value, not %d", len(values))
		}
	}
	destruct := len(names) > 1 && len(values) == 1 || rest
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
		// A local of the context is taken apart in place, and leaves it
		// (§7.3); another value is named first.
		x := e.instantiate(vals[0])
		if x.Kind() != kernel.KFVar || x.Value() != nil || !slices.ContainsFunc(g.scope, func(b binding) bool { return b.fvar == x }) {
			x = e.have(st, "_", e.instantiate(tys[0]), x, d.Pos())
		}
		var pats []syntax.Pattern
		if rest {
			switch p := e.restPattern(st, g, e.instantiate(x.Type()), names, d.Pos()).(type) {
			case *syntax.AnonPat:
				pats = p.Elems
			default:
				// Nothing to take apart: the value is named.
				e.have(st, names[0].Name, e.instantiate(tys[0]), e.instantiate(vals[0]), names[0].Pos())
				return
			}
		} else {
			for _, id := range names {
				pats = append(pats, &syntax.NamePat{Span: syntax.Span{From: id.Pos(), To: id.End()}, Name: &syntax.Path{Parts: []*syntax.Ident{id}}})
			}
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
