package elab

import (
	"goproof/kernel"
	"goproof/syntax"
)

// calc (§7.6). Consecutive steps chain through instances of Trans.

// relation is a relation a R b, as elaborated.
type relation struct {
	kind string // "==", "<=", "<", or another relation
	a, b *kernel.Expr
	// at rebuilds the relation between other values.
	at func(a, b *kernel.Expr) *kernel.Expr
}

// relationOf views the proposition t as a relation between its last two
// arguments. On Nat, a <= b and a < b are both Nat.Ble(…) == true: op,
// the relation as written, tells them apart, and the shape of the left
// side decides only when it is not a comparison.
func (e *elab) relationOf(t *kernel.Expr, op syntax.Expr) (relation, bool) {
	t = e.instantiate(t)
	f, args := kernel.AppArgs(t)
	if isPrelude(f, "Eq") && len(args) == 3 {
		// a <= b is Nat.Ble(a, b) == true, and a < b is Nat.Ble(a + 1, b) == true.
		if g, xs := kernel.AppArgs(args[1]); isPrelude(g, "Nat.Ble") && len(xs) == 2 && isPrelude(args[2], "Bool.true") {
			le := func(a, b *kernel.Expr) *kernel.Expr {
				return kernel.App(f, args[0], kernel.App(g, a, b), args[2])
			}
			if h, ys := kernel.AppArgs(xs[0]); !writtenLe(op) && isPrelude(h, "Nat.Add") && len(ys) == 2 && ys[1].Kind() == kernel.KNatLit && ys[1].Nat().IsUint64() && ys[1].Nat().Uint64() == 1 {
				return relation{"<", ys[0], xs[1], func(a, b *kernel.Expr) *kernel.Expr { return le(succ(a), b) }}, true
			}
			return relation{"<=", xs[0], xs[1], le}, true
		}
		return relation{"==", args[1], args[2], func(a, b *kernel.Expr) *kernel.Expr { return kernel.App(f, args[0], a, b) }}, true
	}
	if len(args) >= 2 {
		n := len(args)
		kind := e.str(f)
		return relation{kind, args[n-2], args[n-1], func(a, b *kernel.Expr) *kernel.Expr {
			return kernel.App(f, append(append([]*kernel.Expr{}, args[:n-2]...), a, b)...)
		}}, true
	}
	return relation{}, false
}

// writtenLe reports whether op is written a <= b or a >= b.
func writtenLe(op syntax.Expr) bool {
	for {
		p, ok := op.(*syntax.Paren)
		if !ok {
			break
		}
		op = p.X
	}
	b, ok := op.(*syntax.Binary)
	return ok && (b.Op == syntax.Le || b.Op == syntax.Ge)
}

func succ(a *kernel.Expr) *kernel.Expr {
	return kernel.App(preludeConst("Nat.Add"), a, kernel.NatLitU(1))
}

// calcTactic runs calc.
func (e *elab) calcTactic(st *proofState, t *syntax.Calc) {
	g := st.goals[0]
	var cur relation
	var proof *kernel.Expr
	for i, step := range t.Steps {
		var rt, p *kernel.Expr
		e.inGoal(g, func() {
			rt = e.prop(step.Relation)
		})
		r, ok := e.relationOf(rt, step.Relation)
		if !ok {
			e.tfail(st, step.Relation.Pos(), "calc: %s is not a relation", e.str(e.instantiate(rt)))
		}
		if i > 0 && !e.unify(step.Relation.Pos(), r.a, cur.b) {
			e.tfail(st, step.Relation.Pos(), "calc: the step starts at %s, not at %s", e.str(e.instantiate(r.a)), e.str(e.instantiate(cur.b)))
		}
		e.inGoal(g, func() {
			p = e.check(step.Proof, e.instantiate(rt))
			e.resume(false)
		})
		r, _ = e.relationOf(rt, step.Relation)
		if i == 0 {
			cur, proof = r, p
			continue
		}
		cur, proof = e.chain(st, step.Relation.Pos(), cur, proof, r, p)
	}
	target := e.target(g)
	res := cur.at(cur.a, cur.b)
	if !e.unify(t.Pos(), res, target) {
		e.tfail(st, t.Pos(), "calc proves %s, not the target %s", e.str(e.instantiate(res)), e.str(target))
	}
	e.close(st, e.instantiate(proof))
}

// chain combines p1 : a R1 b and p2 : b R2 c into a proof of a R c, by
// an instance of Trans[A, R1, R2, R], which determines R.
func (e *elab) chain(st *proofState, pos syntax.Pos, r1 relation, p1 *kernel.Expr, r2 relation, p2 *kernel.Expr) (relation, *kernel.Expr) {
	e.requirePrelude(pos, "Trans")
	a, b, c := e.instantiate(r1.a), e.instantiate(r1.b), e.instantiate(r2.b)
	A := e.instantiate(e.inferType(pos, a))
	rel := func(r relation) *kernel.Expr {
		x, y := kernel.NewLocal("a", kernel.BDefault, A), kernel.NewLocal("b", kernel.BDefault, A)
		return kernel.LamOver([]*kernel.Expr{x, y}, e.instantiate(r.at(x, y)))
	}
	R1, R2 := rel(r1), rel(r2)
	l := e.sortOfType(pos, A)
	R := e.newMeta(kernel.Pi("a", kernel.BDefault, A, kernel.Pi("b", kernel.BDefault, A, propType)), pos, "t", "the relation of the chain")
	goal := kernel.App(preludeConst("Trans", l), A, R1, R2, R)
	r := &resolver{e: e, scope: e.scope, pos: pos}
	inst := r.resolve(goal, 0)
	if r.ambiguous != "" {
		e.tfail(st, pos, "calc: %s", r.ambiguous)
	}
	if inst == nil {
		e.tfail(st, pos, "calc: cannot chain %s with %s: no instance of Trans for them", r1.kind, r2.kind)
	}
	R = e.instantiate(R)
	proof := kernel.App(preludeConst("Trans.trans", l), A, R1, R2, R, inst, a, b, c, p1, p2)
	// Read the relation on variables, so that a + 1 <= c is not taken for
	// a < c.
	x, y := kernel.NewLocal("a", kernel.BDefault, A), kernel.NewLocal("b", kernel.BDefault, A)
	res, ok := e.relationOf(betaAll(kernel.App(R, x, y)), nil)
	if !ok {
		e.tfail(st, pos, "calc: the chain gives %s, which is not a relation", e.str(R))
	}
	res.a, res.b = a, c
	return res, proof
}
