package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// The tactics on equations (§7.4): subst and injection.

// eqSides returns the type and sides of an equation a == b, or ok false.
func eqSides(ty *kernel.Expr) (A, a, b *kernel.Expr, ok bool) {
	f, args := kernel.AppArgs(ty)
	if !isPrelude(f, "Eq") || len(args) != 3 {
		return nil, nil, nil, false
	}
	return args[0], args[1], args[2], true
}

// substVar reports whether v is a local of g without a value that t does
// not mention: a variable that subst can eliminate.
func (e *elab) substVar(g *goal, v, t *kernel.Expr) bool {
	if v.Kind() != kernel.KFVar || v.Value() != nil || e.metaOf(v) != nil {
		return false
	}
	if !slices.ContainsFunc(g.scope, func(b binding) bool { return b.fvar == v }) {
		return false
	}
	return !mentionsAny(e.instantiate(t), map[uint64]bool{v.ID(): true})
}

// substTactic runs subst h, or subst x with the first hypothesis that is
// an equation about x.
func (e *elab) substTactic(st *proofState, t *syntax.Subst) {
	g := st.goals[0]
	i := lookupBinding(g, t.Name.Name)
	if i < 0 {
		e.tfail(st, t.Name.Pos(), "subst: %s is not in the context", t.Name.Name)
	}
	h := g.scope[i].fvar
	if _, _, _, ok := eqSides(e.instantiate(h.Type())); !ok {
		x := h
		h = nil
		for _, b := range g.scope {
			_, a, c, ok := eqSides(e.instantiate(b.fvar.Type()))
			if ok && (a == x && e.substVar(g, a, c) || c == x && e.substVar(g, c, a)) {
				h = b.fvar
				break
			}
		}
		if h == nil {
			e.tfail(st, t.Name.Pos(), "subst: no hypothesis is an equation about %s", t.Name.Name)
		}
	}
	A, a, b, _ := eqSides(e.instantiate(h.Type()))
	if !e.substVar(g, b, a) && !e.substVar(g, a, b) {
		// A side may reduce to a variable: Mk(x, p).Val is x.
		a2, b2 := e.whnf(t.Pos(), a), e.whnf(t.Pos(), b)
		if e.substVar(g, b2, a2) || e.substVar(g, a2, b2) {
			a, b = a2, b2
		}
	}
	// h : t == v (right), or h : v == t.
	var v, tm *kernel.Expr
	right := true
	switch {
	case e.substVar(g, b, a):
		v, tm = b, a
	case e.substVar(g, a, b):
		v, tm, right = a, b, false
	default:
		e.tfail(st, t.Name.Pos(), "subst: neither side of %s is a variable that the other side does not mention", e.str(e.instantiate(h.Type())))
	}
	pos := t.Pos()
	// What depends on v or h is generalized and substituted.
	ids := map[uint64]bool{v.ID(): true, h.ID(): true}
	var kept []binding
	var S []binding
	for _, bd := range g.scope {
		switch {
		case ids[bd.fvar.ID()]:
		case e.dependsOn(bd.fvar, ids):
			ids[bd.fvar.ID()] = true
			S = append(S, bd)
		default:
			kept = append(kept, bd)
		}
	}
	target := e.target(g)
	hOnly := map[uint64]bool{h.ID(): true}
	if !right && (mentionsAny(target, hOnly) || slices.ContainsFunc(S, func(bd binding) bool { return e.dependsOn(bd.fvar, hOnly) })) {
		e.tfail(st, pos, "subst: the goal depends on %s; write it as %s == %s", t.Name.Name, e.str(tm), e.str(v))
	}
	Sx := make([]*kernel.Expr, len(S))
	for k, bd := range S {
		Sx[k] = bd.fvar
	}
	// R(bv, hv) is Π S. target, with bv for v and hv for h.
	R := func(bv, hv *kernel.Expr) *kernel.Expr {
		return e.replace(e.piOver(Sx, target), []*kernel.Expr{v, h}, []*kernel.Expr{bv, hv})
	}
	// The new goal: the dependents and the target, with t for v.
	refl := e.refl(pos, A, tm)
	from, to := []*kernel.Expr{v, h}, []*kernel.Expr{tm, refl}
	scope := slices.Clone(kept)
	newS := make([]*kernel.Expr, len(S))
	for k, bd := range S {
		x := bd.fvar
		if x.Value() != nil {
			newS[k] = kernel.NewLetFVar(x.Name(), e.replace(e.instantiate(x.Type()), from, to), e.replace(e.instantiate(x.Value()), from, to))
		} else {
			newS[k] = kernel.NewLocal(x.Name(), x.Info(), e.replace(e.instantiate(x.Type()), from, to))
		}
		from, to = append(from, x), append(to, newS[k])
		scope = append(scope, binding{name: bd.name, fvar: newS[k]})
	}
	ng := e.newGoal(e.replace(target, from, to), scope, pos)
	m := e.addMeta(e.piOver(newS, ng.mv.Type()), ctxOf(kept), pos, "subst", "a substituted goal")
	e.delay(e.metaOf(m), newS, ng.mv)
	al := e.sortOfType(pos, A)
	bv := kernel.NewLocal("b", kernel.BDefault, A)
	var rec *kernel.Expr
	if right {
		hb := kernel.NewLocal("h", kernel.BDefault, e.eq(pos, A, tm, bv))
		body := R(bv, hb)
		mot := e.lamOver([]*kernel.Expr{bv, hb}, body)
		rl := e.sortOfType(pos, R(v, h))
		rec = kernel.App(preludeConst("Eq.Rec", rl, al), A, tm, mot, m, v, h)
	} else {
		// h : v == t: the motive is R(b) -> R(v), started from the
		// identity at v.
		hb := kernel.NewLocal("h", kernel.BDefault, e.eq(pos, A, v, bv))
		rv := R(v, h)
		body := kernel.Pi("r", kernel.BDefault, R(bv, h), rv)
		mot := e.lamOver([]*kernel.Expr{bv, hb}, body)
		rl := e.sortOfType(pos, body)
		id := kernel.Lam("r", kernel.BDefault, rv, kernel.BVar(0))
		rec = kernel.App(kernel.App(preludeConst("Eq.Rec", rl, al), A, v, mot, id, tm, h), m)
	}
	var args []*kernel.Expr
	for _, x := range Sx {
		if x.Value() == nil {
			args = append(args, x)
		}
	}
	e.assign(e.goalMeta(g), kernel.App(rec, args...))
	st.goals[0] = ng
}

// injection runs injection h: for h : C(a…) == C(b…), it adds the
// equations of the fields by C's NoConfusion; for different constructors,
// it closes the goal.
func (e *elab) injection(st *proofState, t *syntax.Injection) {
	g := st.goals[0]
	pos := t.Pos()
	i := lookupBinding(g, t.Hyp.Name)
	if i < 0 {
		e.tfail(st, t.Hyp.Pos(), "injection: %s is not in the context", t.Hyp.Name)
	}
	h := g.scope[i].fvar
	notCtors := func() {
		e.tfail(st, t.Hyp.Pos(), "injection: %s is not an equation between constructor applications", t.Hyp.Name)
	}
	ty := e.instantiate(h.Type())
	A, a, b, ok := eqSides(ty)
	if !ok {
		if A, a, b, ok = eqSides(e.whnf(pos, ty)); !ok {
			notCtors()
		}
	}
	ca, cb := e.ctorHead(pos, a), e.ctorHead(pos, b)
	if ca == nil || cb == nil {
		notCtors()
	}
	target := e.target(g)
	u := e.sortOf(&syntax.Name{}, target)
	nc := e.noConfusionApp([]*kernel.Expr{A, a, b}, h, target, u, pos)
	if nc == nil {
		notCtors()
	}
	if *ca != *cb {
		e.close(st, nc)
		return
	}
	nct := e.whnf(pos, e.inferType(pos, nc))
	if nct.Kind() != kernel.KPi {
		notCtors()
	}
	D := nct.Type()
	// The equations: the binders of D before the target.
	n := piDepth(D) - piDepth(target)
	trivial := make([]bool, n)
	d := D
	nontrivial := 0
	for k := range n {
		trivial[k] = isTrivialEq(d.Type())
		if !trivial[k] {
			nontrivial++
		}
		d = d.Body()
	}
	if len(t.Names) > nontrivial {
		eqs := "equations"
		if nontrivial == 1 {
			eqs = "equation"
		}
		e.tfail(st, t.Names[0].Pos(), "injection: %d names, but %d %s", len(t.Names), nontrivial, eqs)
	}
	ng := e.newGoal(D, g.scope, pos)
	e.assign(e.goalMeta(g), kernel.App(nc, ng.mv))
	st.goals[0] = ng
	drop := map[uint64]bool{}
	names := t.Names
	for k := range n {
		name := ""
		switch {
		case trivial[k]:
			name = "_"
		case len(names) > 0:
			name, names = names[0].Name, names[1:]
		default:
			name = freshName(st.goals[0].scope, t.Hyp.Name)
		}
		x := e.introOne(st, name, pos)
		if trivial[k] {
			drop[x.ID()] = true
		}
	}
	ng = st.goals[0]
	ng.scope = slices.DeleteFunc(ng.scope, func(bd binding) bool { return drop[bd.fvar.ID()] })
}

// piDepth counts the leading binders of t, without unfolding.
func piDepth(t *kernel.Expr) int {
	n := 0
	for t.Kind() == kernel.KPi {
		t, n = t.Body(), n+1
	}
	return n
}

// isTrivialEq reports whether t is an equation, or a heterogeneous one,
// between equal terms.
func isTrivialEq(t *kernel.Expr) bool {
	f, args := kernel.AppArgs(t)
	switch {
	case isPrelude(f, "Eq") && len(args) == 3:
		return kernel.Equal(args[1], args[2])
	case isPrelude(f, "HEq") && len(args) == 4:
		return kernel.Equal(args[0], args[2]) && kernel.Equal(args[1], args[3])
	}
	return false
}

// funext runs funext x, y (§7.4): for each name, or once without names,
// it reduces f == g between functions to f(x) == g(x) by Funext of
// std/logic, and introduces x.
func (e *elab) funext(st *proofState, t *syntax.Funext) {
	fe := kernel.MkName("std/logic", "Funext")
	if _, ok := e.c.env.Lookup(fe); !ok {
		e.tfail(st, t.Pos(), "funext needs the theorem Funext of std/logic (§8.7): import it")
	}
	names := []string{""}
	if t.Names != nil {
		names = nil
		for _, id := range t.Names {
			names = append(names, id.Name)
		}
	}
	pos := t.Pos()
	for _, name := range names {
		target := e.target(st.goals[0])
		F, f, g, ok := eqSides(target)
		if !ok {
			F, f, g, ok = eqSides(e.whnf(pos, target))
		}
		var pi *kernel.Expr
		if ok {
			pi = e.whnf(pos, F)
		}
		if !ok || pi.Kind() != kernel.KPi {
			e.tfail(st, pos, "funext: the target is not an equation between functions")
		}
		A := pi.Type()
		x := kernel.NewLocal(pi.Name(), kernel.BDefault, A)
		Bx := kernel.Instantiate(pi.Body(), x)
		u, v := e.sortOfType(pos, A), e.sortOfType(pos, Bx)
		B := kernel.LamOver([]*kernel.Expr{x}, Bx)
		xs := []*kernel.Expr{x}
		nt := kernel.PiOver(xs, e.eq(pos, Bx, headBeta(f, xs), headBeta(g, xs)))
		g0 := st.goals[0]
		ng := e.newGoal(nt, g0.scope, pos)
		e.assign(e.goalMeta(g0), kernel.App(kernel.Const(fe, u, v), A, B, f, g, ng.mv))
		st.goals[0] = ng
		e.introOne(st, name, pos)
	}
}
