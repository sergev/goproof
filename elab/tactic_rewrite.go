package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// rewrite runs rewrite (§7.4): each rule in order, on the target or on
// the hypotheses named after at, then rfl if it closes the goal.
func (e *elab) rewrite(st *proofState, t *syntax.Rewrite) {
	var rules []syntax.Expr
	for _, r := range t.Rules {
		rules = append(rules, r.Rule)
	}
	skip := ruleNames(rules)
	for _, r := range t.Rules {
		ok := e.atLocations(st, t.At, skip, func(id *syntax.Ident) {
			if id == nil {
				e.rewriteTarget(st, r)
			} else {
				e.rewriteHyp(st, r, id)
			}
		})
		if !ok {
			e.tfail(st, r.Pos(), "rewrite: the rule applies nowhere")
		}
	}
	if len(st.goals) > 0 {
		e.attempt(st, func() { e.rfl(st, t.Pos()) })
	}
}

// eqRule is an equation a == b to rewrite with, at type A.
type eqRule struct {
	proof, A, lhs, rhs *kernel.Expr
	ls                 []*kernel.Level // Eq's level
}

// rule elaborates a rewrite rule in the main goal. Its parameters become
// metavariables, which the first match fills in. With <-, the equation is
// reversed.
func (e *elab) rule(st *proofState, r *syntax.RewriteRule) eqRule {
	var h, ty *kernel.Expr
	e.inGoal(st.goals[0], func() { h, ty = e.elab(r.Rule, nil) })
	return e.ruleOf(st, h, ty, r.Reverse, r.Pos())
}

// ruleOf is rule for the term h of type ty.
func (e *elab) ruleOf(st *proofState, h, ty *kernel.Expr, reverse bool, pos syntax.Pos) eqRule {
	g := st.goals[0]
	e.inGoal(g, func() {
		for {
			ty = e.instantiate(ty)
			f, args := kernel.AppArgs(ty)
			if isPrelude(f, "Eq") && len(args) == 3 {
				break
			}
			if isPrelude(f, "Iff") && len(args) == 2 {
				// a <-> b is a == b by propositional extensionality.
				pe := kernel.MkName("std/logic", "Propext")
				if _, ok := e.c.env.Lookup(pe); !ok {
					e.tfail(st, pos, "cannot rewrite with an equivalence: it needs the axiom Propext of std/logic (§8.7)")
				}
				h = kernel.App(kernel.Const(pe), args[0], args[1], h)
				ty = kernel.App(preludeConst("Eq", kernel.LNum(1)), propType, args[0], args[1])
				break
			}
			w := e.whnf(pos, ty)
			if w.Kind() != kernel.KPi {
				if f, _ := kernel.AppArgs(w); isPrelude(f, "Eq") {
					ty = w
					continue
				}
				e.tfail(st, pos, "cannot rewrite with %s: its type %s is not an equation", e.str(e.instantiate(h)), e.str(ty))
			}
			a := e.newMeta(w.Type(), pos, w.Name(), "the argument "+w.Name()+" of the rule")
			h = kernel.App(h, a)
			ty = kernel.Instantiate(w.Body(), a)
		}
	})
	f, args := kernel.AppArgs(ty)
	q := eqRule{proof: h, A: args[0], lhs: args[1], rhs: args[2], ls: f.Levels()}
	if reverse {
		q.proof = kernel.App(preludeConst("Eq.Symm", q.ls...), q.A, q.lhs, q.rhs, q.proof)
		q.lhs, q.rhs = q.rhs, q.lhs
	}
	return q
}

// abstractRule finds the first instance of the rule's left side in t,
// which fills in the rule's parameters, and abstracts its occurrences: it
// returns the motive λ(x). t[lhs := x].
func (e *elab) abstractRule(st *proofState, q *eqRule, t *kernel.Expr, pos syntax.Pos) *kernel.Expr {
	lhs := e.instantiate(q.lhs)
	head, _ := kernel.AppArgs(lhs)
	var found *kernel.Expr
	forEachExpr(t, func(s *kernel.Expr) bool {
		if found != nil {
			return false
		}
		if s.HasLooseBVars() || s.Kind() == kernel.KSort {
			return true
		}
		if e.metaOf(head) == nil {
			sh, _ := kernel.AppArgs(s)
			if !sameHead(sh, head) && !sameHead(e.memberHead(sh, s), e.memberHead(head, lhs)) {
				return true
			}
		}
		if e.matchKeyed(pos, lhs, s) {
			found = s
			return false
		}
		return true
	})
	if found == nil {
		e.tfail(st, pos, "rewrite: did not find %s in %s", e.str(e.instantiate(q.lhs)), e.str(t))
	}
	// The occurrences are those of the instance found, which is the left
	// side up to definitional equality.
	q.lhs, q.rhs, q.proof, q.A = found, e.instantiate(q.rhs), e.instantiate(q.proof), e.instantiate(q.A)
	if ms := e.metas(q.proof); len(ms) > 0 {
		e.tfail(st, pos, "rewrite: cannot infer %s", ms[0].what)
	}
	x := kernel.NewLocal("x", kernel.BDefault, q.A)
	body := replaceTerm(t, q.lhs, x)
	motive := kernel.LamOver([]*kernel.Expr{x}, body)
	if !e.protect(func() { e.inferType(pos, motive) }) {
		e.tfail(st, pos, "rewrite: the motive %s is not type correct", e.str(motive))
	}
	return motive
}

// matchKeyed unifies a pattern with a term of the same head: argument by
// argument, so that the head is not unfolded to make them match. Like
// Lean's kabstract, it unfolds no definitions but class members, and a
// match that leaves a problem postponed is no match.
func (e *elab) matchKeyed(pos syntax.Pos, p, t *kernel.Expr) bool {
	f, as := kernel.AppArgs(p)
	g, bs := kernel.AppArgs(t)
	if e.metaOf(f) == nil && !sameHead(f, g) {
		// A class member at a known instance matches its implementation,
		// as a + b on Int matches Int.Add(a, b).
		if u := e.unfoldMember(p); u != nil {
			return e.matchKeyed(pos, u, t)
		}
		if u := e.unfoldMember(t); u != nil {
			return e.matchKeyed(pos, p, u)
		}
		return e.match(pos, p, t)
	}
	if e.metaOf(f) != nil {
		return e.match(pos, p, t)
	}
	if len(as) != len(bs) {
		return false
	}
	mk := e.mark()
	ok := true
	switch f.Kind() {
	case kernel.KProj:
		ok = e.match(pos, f.Arg(), g.Arg())
	case kernel.KConst:
		u := unifier{e: e, pos: pos, reducible: true}
		ok = u.levels(f.Levels(), g.Levels()) && len(e.mctx.postponed) == len(mk.postponed)
	}
	for i := 0; ok && i < len(as); i++ {
		ok = !e.etaOnly(as[i], bs[i]) && e.match(pos, as[i], bs[i])
	}
	if !ok {
		e.undo(mk)
	}
	return ok
}

// etaOnly reports whether the pattern p is a constructor of a structure,
// not an interface, and t is not built by it: they would unify only by
// eta, which would let Set{?p}.Has(x) match s.Has(x) for every set s.
func (e *elab) etaOnly(p, t *kernel.Expr) bool {
	f, _ := kernel.AppArgs(e.instantiate(p))
	if f.Kind() != kernel.KConst {
		return false
	}
	d, ok := e.c.env.Lookup(f.ConstName())
	if !ok {
		return false
	}
	ci, ok := d.Ctor()
	if !ok {
		return false
	}
	td, _ := e.c.env.Lookup(ci.Induct)
	ii, _ := td.Inductive()
	if !ii.IsStruct {
		return false
	}
	if obj := e.c.object(ci.Induct); obj == nil || obj.class {
		return false
	}
	g, _ := kernel.AppArgs(e.instantiate(t))
	return !sameHead(f, g)
}

// match unifies a and b for matching: in reducible mode, with nothing
// postponed.
func (e *elab) match(pos syntax.Pos, a, b *kernel.Expr) bool {
	mk := e.mark()
	u := unifier{e: e, pos: pos, reducible: true}
	if !u.unify(e.instantiate(a), e.instantiate(b)) || len(e.mctx.postponed) > len(mk.postponed) {
		e.undo(mk)
		return false
	}
	return true
}

// replaceTerm replaces the occurrences of u in t by x.
func replaceTerm(t, u, x *kernel.Expr) *kernel.Expr {
	var rec func(t *kernel.Expr, depth int) *kernel.Expr
	rec = func(t *kernel.Expr, depth int) *kernel.Expr {
		if kernel.Equal(t, kernel.LiftLoose(u, 0, depth)) {
			return kernel.LiftLoose(x, 0, depth)
		}
		switch t.Kind() {
		case kernel.KApp:
			return kernel.App(rec(t.Fn(), depth), rec(t.Arg(), depth))
		case kernel.KLam:
			return kernel.Lam(t.Name(), t.Info(), rec(t.Type(), depth), rec(t.Body(), depth+1))
		case kernel.KPi:
			return kernel.Pi(t.Name(), t.Info(), rec(t.Type(), depth), rec(t.Body(), depth+1))
		case kernel.KLet:
			return kernel.Let(t.Name(), rec(t.Type(), depth), rec(t.Value(), depth), rec(t.Body(), depth+1))
		case kernel.KProj:
			return kernel.Proj(t.ConstName(), t.Index(), rec(t.Arg(), depth))
		}
		return t
	}
	return rec(t, 0)
}

// transport proves motive(to) from p : motive(from), with eq : from == to
// at type A.
func (e *elab) transport(q eqRule, motive, p, from, to, eq *kernel.Expr, pos syntax.Pos) *kernel.Expr {
	x := kernel.NewLocal("x", kernel.BDefault, q.A)
	h := kernel.NewLocal("h", kernel.BDefault, kernel.App(preludeConst("Eq", q.ls...), q.A, from, x))
	body := headBeta(motive, []*kernel.Expr{x})
	m := kernel.LamOver([]*kernel.Expr{x, h}, body)
	u := e.sortOf(&syntax.Name{}, body)
	return kernel.App(preludeConst("Eq.Rec", append([]*kernel.Level{u}, q.ls...)...), q.A, from, m, p, to, eq)
}

// rewriteTarget rewrites the target: the new goal is target[lhs := rhs].
func (e *elab) rewriteTarget(st *proofState, r *syntax.RewriteRule) {
	e.rewriteTargetWith(st, e.rule(st, r), r.Pos())
}

func (e *elab) rewriteTargetWith(st *proofState, q eqRule, pos syntax.Pos) {
	g := st.goals[0]
	motive := e.abstractRule(st, &q, e.target(g), pos)
	ng := e.newGoal(headBeta(motive, []*kernel.Expr{q.rhs}), g.scope, pos)
	// From the new goal at rhs to the target at lhs, by rhs == lhs.
	sym := kernel.App(preludeConst("Eq.Symm", q.ls...), q.A, q.lhs, q.rhs, q.proof)
	e.assign(e.goalMeta(g), e.transport(q, motive, ng.mv, q.rhs, q.lhs, sym, pos))
	st.goals[0] = ng
}

// rewriteHyp rewrites the hypothesis named id, which becomes a new one of
// the same name.
func (e *elab) rewriteHyp(st *proofState, r *syntax.RewriteRule, id *syntax.Ident) {
	e.rewriteHypWith(st, func() eqRule { return e.rule(st, r) }, id, r.Pos())
}

func (e *elab) rewriteHypWith(st *proofState, rule func() eqRule, id *syntax.Ident, pos syntax.Pos) {
	g := st.goals[0]
	var hyp *kernel.Expr
	k := -1
	for j := len(g.scope) - 1; j >= 0; j-- {
		if g.scope[j].name == id.Name {
			hyp, k = g.scope[j].fvar, j
			break
		}
	}
	if hyp == nil {
		e.tfail(st, id.Pos(), "%s is not in the context", id.Name)
	}
	q := rule()
	ty := e.instantiate(hyp.Type())
	motive := e.abstractRule(st, &q, ty, pos)
	nty := headBeta(motive, []*kernel.Expr{q.rhs})
	p := e.transport(q, motive, hyp, q.lhs, q.rhs, q.proof, pos)
	e.have(st, id.Name, nty, p, id.Pos())
	// The old hypothesis is no longer visible.
	ng := st.goals[0]
	ng.scope = slices.Delete(slices.Clone(ng.scope), k, k+1)
}

// memberHead returns the head of t, a class member at a known instance
// unfolded to its implementation; h is the head of t.
func (e *elab) memberHead(h, t *kernel.Expr) *kernel.Expr {
	if u := e.unfoldMember(t); u != nil {
		h, _ = kernel.AppArgs(u)
	}
	return h
}
