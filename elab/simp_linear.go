package elab

import (
	"math/big"
	"slices"

	"goproof/kernel"
)

// The linear normal form of simp on Nat and Int (§7.8): a sum of
// products of literals and atoms becomes the sum of its atoms, in the
// order of termLess, each with its coefficient, then its constant. The
// proof reifies both as omega does, and applies Term.NormEq, which the
// kernel checks by computing their linear combinations; on Nat, through
// Int.OfNat, which is injective.

// linArith tells which arithmetic a type has: Nat, Int, or none.
func (s *simpRun) linArith(A *kernel.Expr) string {
	e := s.e
	switch {
	case isPrelude(A, "Nat") || e.isDefEq(s.pos, A, natType):
		return "Nat"
	case isPrelude(A, "Int") || e.isDefEq(s.pos, A, intType()):
		return "Int"
	}
	return ""
}

// isLinearHead reports whether t is an arithmetic operation that the
// normal form handles, in the arithmetic kind.
func isLinearHead(t *kernel.Expr, kind string) bool {
	f, args := kernel.AppArgs(t)
	if kind == "Nat" {
		return (isPrelude(f, "Nat.Add") || isPrelude(f, "Nat.Mul")) && len(args) == 2
	}
	switch n := shortName(f); {
	case n == "Add.add" || n == "Sub.sub" || n == "Mul.mul":
		return len(args) == 4
	case n == "Neg.neg":
		return len(args) == 3
	}
	return false
}

// monomial is a coefficient and an atom, as the user writes it.
type monomial struct {
	k *big.Int
	x *kernel.Expr
}

// linearForm reads t of the arithmetic kind as a linear combination over
// the atoms of o.
func (o *omegaRun) linearForm(t *kernel.Expr, kind string) (*oterm, olin) {
	var T *oterm
	if kind == "Nat" {
		T = o.reifyNat(t)
	} else {
		T = o.reify(t)
	}
	return T, T.linear()
}

// monomials returns the non-zero terms of l, in the order of termLess of
// their atoms, as the user writes them: on Nat, without the cast.
func (o *omegaRun) monomials(l olin, kind string) []monomial {
	var ms []monomial
	for i, k := range l.cs {
		if k.Sign() == 0 {
			continue
		}
		x := o.atoms[i]
		if kind == "Nat" {
			_, args := kernel.AppArgs(x)
			x = args[0]
		}
		ms = append(ms, monomial{k, x})
	}
	slices.SortStableFunc(ms, func(a, b monomial) int {
		switch {
		case termLess(o.e, a.x, b.x):
			return -1
		case termLess(o.e, b.x, a.x):
			return 1
		}
		return 0
	})
	return ms
}

// build writes the monomials and the constant c as a term of the kind.
func (s *simpRun) build(ms []monomial, c *big.Int, kind string) *kernel.Expr {
	e := s.e
	lit := func(n *big.Int) *kernel.Expr {
		if kind == "Nat" {
			return natLit(n)
		}
		t, _ := e.classCall(s.pos, "OfNat.ofNat", intType(), natLit(n))
		return t
	}
	op := func(name string, a, b *kernel.Expr) *kernel.Expr {
		if kind == "Nat" {
			return kernel.App(pc("Nat."+name), a, b)
		}
		t, _ := e.classCall(s.pos, map[string]string{"Add": "Add.add", "Sub": "Sub.sub", "Mul": "Mul.mul"}[name], nil, a, b)
		return t
	}
	mono := func(k *big.Int, x *kernel.Expr) *kernel.Expr {
		if k.Cmp(bigInt(1)) == 0 {
			return x
		}
		return op("Mul", lit(k), x)
	}
	var t *kernel.Expr
	for _, m := range ms {
		abs := new(big.Int).Abs(m.k)
		switch {
		case t == nil && m.k.Sign() > 0:
			t = mono(abs, m.x)
		case t == nil:
			t, _ = e.classCall(s.pos, "Neg.neg", nil, mono(abs, m.x))
		case m.k.Sign() > 0:
			t = op("Add", t, mono(abs, m.x))
		default:
			t = op("Sub", t, mono(abs, m.x))
		}
	}
	switch {
	case t == nil:
		if c.Sign() < 0 {
			t, _ = e.classCall(s.pos, "Neg.neg", nil, lit(new(big.Int).Neg(c)))
			return t
		}
		return lit(c)
	case c.Sign() > 0:
		return op("Add", t, lit(c))
	case c.Sign() < 0:
		return op("Sub", t, lit(new(big.Int).Neg(c)))
	}
	return t
}

// normEq proves t == u, given their terms T and U over the atoms of o, by
// Term.NormEq: on Nat, through OfNatInj.
func (o *omegaRun) normEq(t, u *kernel.Expr, T, U *oterm, kind string) *kernel.Expr {
	refl := kernel.App(preludeConst("Eq.Refl", kernel.LNum(1)), boolType, pc("Bool.true"))
	p := kernel.App(pc("Term.NormEq"), T.expr(), U.expr(), listOf(intType(), o.atoms), refl)
	if kind == "Nat" {
		p = kernel.App(pc("OfNatInj"), t, u, p)
	}
	return p
}

// linear rewrites the arithmetic term t, of type A, to its normal form:
// it returns it and a proof of t == u, or nil if t is in normal form.
func (s *simpRun) linear(t, A *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	kind := s.linArith(A)
	if kind == "" || !isLinearHead(t, kind) || t.HasLooseBVars() {
		return t, nil
	}
	e := s.e
	if _, ok := e.c.env.Lookup(kernel.MkName(preludePath, "Term", "NormEq")); !ok {
		return t, nil // in the prelude
	}
	o := &omegaRun{e: e, pos: s.pos, sides: map[int][]ohyp{}}
	T, l := o.linearForm(t, kind)
	u := s.build(o.monomials(l, kind), l.c, kind)
	if kernel.Equal(u, t) {
		return t, nil
	}
	U, _ := o.linearForm(u, kind)
	s.step("linear arithmetic", t, u)
	return u, o.normEq(t, u, T, U, kind)
}

// cancel rewrites a comparison a == b, a <= b, or a < b on Nat or Int
// whose sides share terms to one without them: it returns it and a proof
// of the equivalence, by omega, or nil.
func (s *simpRun) cancel(p *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	f, args := kernel.AppArgs(p)
	var a, b, A *kernel.Expr
	var rebuild func(a, b *kernel.Expr) *kernel.Expr
	switch {
	case isPrelude(f, "Eq") && len(args) == 3 && isPrelude(args[2], "Bool.true"):
		// a <= b on Nat: Nat.Ble(a, b) == true, and a < b: Nat.Ble(a + 1, b).
		g, bargs := kernel.AppArgs(args[1])
		if !isPrelude(g, "Nat.Ble") || len(bargs) != 2 {
			return p, nil
		}
		A, a, b = natType, bargs[0], bargs[1]
		rebuild = func(x, y *kernel.Expr) *kernel.Expr { return kernel.App(f, args[0], kernel.App(g, x, y), args[2]) }
	case isPrelude(f, "Eq") && len(args) == 3:
		A, a, b = args[0], args[1], args[2]
		rebuild = func(x, y *kernel.Expr) *kernel.Expr { return kernel.App(f, A, x, y) }
	case (shortName(f) == "LE.le" || shortName(f) == "LT.lt") && len(args) == 4:
		A, a, b = args[0], args[2], args[3]
		rebuild = func(x, y *kernel.Expr) *kernel.Expr { return kernel.App(f, args[0], args[1], x, y) }
	default:
		return p, nil
	}
	kind := s.linArith(A)
	if kind == "" || p.HasLooseBVars() {
		return p, nil
	}
	if _, ok := e.c.env.Lookup(kernel.MkName(preludePath, "Term", "NormEq")); !ok {
		return p, nil
	}
	o := &omegaRun{e: e, pos: s.pos, sides: map[int][]ohyp{}}
	_, la := o.linearForm(a, kind)
	_, lb := o.linearForm(b, kind)
	common := func(x, y *big.Int) *big.Int {
		if x.Sign() == 0 || x.Sign() != y.Sign() {
			return bigInt(0)
		}
		if new(big.Int).Abs(x).Cmp(new(big.Int).Abs(y)) <= 0 {
			return x
		}
		return y
	}
	at := func(cs []*big.Int, i int) *big.Int {
		if i < len(cs) {
			return cs[i]
		}
		return bigInt(0)
	}
	n := max(len(la.cs), len(lb.cs))
	c := olin{common(la.c, lb.c), make([]*big.Int, n)}
	some := c.c.Sign() != 0
	for i := range n {
		c.cs[i] = common(at(la.cs, i), at(lb.cs, i))
		some = some || c.cs[i].Sign() != 0
	}
	if !some {
		return p, nil
	}
	neg := c.scale(bigInt(-1))
	ra, rb := la.add(neg), lb.add(neg)
	q := rebuild(s.build(o.monomials(ra, kind), ra.c, kind), s.build(o.monomials(rb, kind), rb.c, kind))
	proof := s.iffByOmega(p, q)
	if proof == nil {
		return p, nil
	}
	s.step("cancellation", p, q)
	return q, proof
}

// iffByOmega proves p <-> q by omega, both ways, or returns nil.
func (s *simpRun) iffByOmega(p, q *kernel.Expr) *kernel.Expr {
	e := s.e
	way := func(from, to *kernel.Expr) *kernel.Expr {
		h := kernel.NewLocal("h", kernel.BDefault, from)
		pf := e.omegaProve(s.pos, to, nil, [][2]*kernel.Expr{{from, h}})
		if pf == nil {
			return nil
		}
		return kernel.LamOver([]*kernel.Expr{h}, pf)
	}
	mp := way(p, q)
	if mp == nil {
		return nil
	}
	mpr := way(q, p)
	if mpr == nil {
		return nil
	}
	return kernel.App(pc("Iff.Mk"), p, q, mp, mpr)
}
