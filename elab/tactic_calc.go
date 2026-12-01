package elab

import (
	"goproof/kernel"
	"goproof/syntax"
)

// calc (§7.6). Until interfaces (M10), the steps chain == with any
// relation, through Eq.Rec, and <= and < on Nat with each other, through
// Nat.LeTrans.

// relation is a relation a R b, as elaborated.
type relation struct {
	kind string // "==", "<=", "<", or another relation
	a, b *kernel.Expr
	// at rebuilds the relation between other values.
	at func(a, b *kernel.Expr) *kernel.Expr
}

// relationOf views the proposition t as a relation between its last two
// arguments.
func (e *elab) relationOf(t *kernel.Expr) (relation, bool) {
	t = e.instantiate(t)
	f, args := kernel.AppArgs(t)
	if isPrelude(f, "Eq") && len(args) == 3 {
		// a <= b is Nat.Ble(a, b) == true, and a < b is Nat.Ble(a + 1, b) == true.
		if g, xs := kernel.AppArgs(args[1]); isPrelude(g, "Nat.Ble") && len(xs) == 2 && isPrelude(args[2], "Bool.true") {
			le := func(a, b *kernel.Expr) *kernel.Expr {
				return kernel.App(f, args[0], kernel.App(g, a, b), args[2])
			}
			if h, ys := kernel.AppArgs(xs[0]); isPrelude(h, "Nat.Add") && len(ys) == 2 && ys[1].Kind() == kernel.KNatLit && ys[1].Nat().IsUint64() && ys[1].Nat().Uint64() == 1 {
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
		r, ok := e.relationOf(rt)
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
		r, _ = e.relationOf(rt)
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

// chain combines p1 : a R1 b and p2 : b R2 c into a proof of a R c.
func (e *elab) chain(st *proofState, pos syntax.Pos, r1 relation, p1 *kernel.Expr, r2 relation, p2 *kernel.Expr) (relation, *kernel.Expr) {
	a, b, c := e.instantiate(r1.a), e.instantiate(r1.b), e.instantiate(r2.b)
	eqParts := func(r relation) (A *kernel.Expr, ls []*kernel.Level) {
		f, args := kernel.AppArgs(e.instantiate(r.at(r.a, r.b)))
		return args[0], f.Levels()
	}
	switch {
	case r1.kind == "==" && r2.kind == "==":
		A, ls := eqParts(r1)
		return relation{"==", a, c, r1.at}, kernel.App(preludeConst("Eq.Trans", ls...), A, a, b, c, p1, p2)
	case r1.kind == "==":
		// From b R c to a R c, by b == a.
		A, ls := eqParts(r1)
		sym := kernel.App(preludeConst("Eq.Symm", ls...), A, a, b, p1)
		x := kernel.NewLocal("x", kernel.BDefault, A)
		motive := kernel.LamOver([]*kernel.Expr{x}, r2.at(x, c))
		q := eqRule{A: A, ls: ls}
		return relation{r2.kind, a, c, r2.at}, e.transport(q, motive, p2, b, a, sym, pos)
	case r2.kind == "==":
		// From a R b to a R c, by b == c.
		A, ls := eqParts(r2)
		x := kernel.NewLocal("x", kernel.BDefault, A)
		motive := kernel.LamOver([]*kernel.Expr{x}, r1.at(a, x))
		q := eqRule{A: A, ls: ls}
		return relation{r1.kind, a, c, r1.at}, e.transport(q, motive, p1, b, c, p2, pos)
	case (r1.kind == "<=" || r1.kind == "<") && (r2.kind == "<=" || r2.kind == "<"):
		leTrans := func(i, j, k, h1, h2 *kernel.Expr) *kernel.Expr {
			return kernel.App(preludeConst("Nat.LeTrans"), i, j, k, h1, h2)
		}
		switch {
		case r1.kind == "<=" && r2.kind == "<=":
			return relation{"<=", a, c, r1.at}, leTrans(a, b, c, p1, p2)
		case r1.kind == "<" && r2.kind == "<=":
			// a + 1 <= b <= c.
			return relation{"<", a, c, r1.at}, leTrans(succ(a), b, c, p1, p2)
		case r1.kind == "<=" && r2.kind == "<":
			// a + 1 <= b + 1 <= c, the first by computation.
			return relation{"<", a, c, r2.at}, leTrans(succ(a), succ(b), c, p1, p2)
		default:
			// a + 1 <= b <= b + 1 <= c.
			step := kernel.App(preludeConst("Nat.LeStep"), succ(a), b, p1)
			return relation{"<", a, c, r1.at}, leTrans(succ(a), succ(b), c, step, p2)
		}
	}
	e.c.unsupported(pos, "chaining "+r1.kind+" with "+r2.kind+" in calc, which needs the Trans interface, is", "M10")
	panic(bailout{})
}
