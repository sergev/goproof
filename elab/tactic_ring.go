package elab

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// ring (§7.8) proves an equation in a commutative semiring or ring by
// reflection: both sides become the prelude's RingExprs over atoms, and
// RingCheckSound (in a semiring) or RingCheckRSound (in a ring) makes
// the kernel's comparison of their normal forms a proof (ring.gp). The
// normal forms are first compared here, to report a failure with them.

// ringRun is the state of one ring.
type ringRun struct {
	e     *elab
	pos   syntax.Pos
	A     *kernel.Expr
	ring  bool // a CommRing, with negation and subtraction
	nat   bool // Nat, whose operators are the kernel's functions
	atoms []*kernel.Expr
}

// rexpr mirrors the prelude's RingExpr.
type rexpr struct {
	kind string // Atom, Num, Add, Mul, Pow, Neg, Sub
	i    int
	n    *big.Int
	a, b *rexpr
}

func (x *rexpr) expr() *kernel.Expr {
	c := func(k string) *kernel.Expr { return pc("RingExpr." + k) }
	switch x.kind {
	case "Atom":
		return kernel.App(c("Atom"), natLit(bigInt(int64(x.i))))
	case "Num":
		return kernel.App(c("Num"), natLit(x.n))
	case "Pow":
		return kernel.App(c("Pow"), x.a.expr(), natLit(x.n))
	case "Neg":
		return kernel.App(c("Neg"), x.a.expr())
	}
	return kernel.App(c(x.kind), x.a.expr(), x.b.expr())
}

func (e *elab) ringTactic(st *proofState, pos syntax.Pos) {
	g := st.goals[0]
	var proof *kernel.Expr
	e.inGoal(g, func() { proof = e.ringProof(st, pos, e.instantiate(e.target(g))) })
	e.close(st, proof)
}

// ringProof proves the equation target, or fails.
func (e *elab) ringProof(st *proofState, pos syntax.Pos, target *kernel.Expr) *kernel.Expr {
	f, args := kernel.AppArgs(target)
	if !isPrelude(f, "Eq") || len(args) != 3 {
		if w := e.whnf(pos, target); w != target {
			if f, args = kernel.AppArgs(w); !isPrelude(f, "Eq") || len(args) != 3 {
				e.tfail(st, pos, "ring: the target %s is not an equation", e.str(target))
			}
		} else {
			e.tfail(st, pos, "ring: the target %s is not an equation", e.str(target))
		}
	}
	A := args[0]
	r := &ringRun{e: e, pos: pos, A: A, nat: e.isDefEq(pos, A, natType)}
	class, lemma := "CommRing", "RingCheckRSound"
	mk := e.mark()
	_, inst, _ := e.resolveNow(pos, class, A)
	if inst == nil {
		e.undo(mk)
		class, lemma = "CommSemiring", "RingCheckSound"
		_, inst, _ = e.resolveNow(pos, class, A)
		if inst == nil {
			e.tfail(st, pos, "ring: %s is not a commutative semiring: no instance of CommSemiring[%s]", e.str(A), e.str(A))
		}
	} else {
		r.ring = true
	}
	inst = e.instantiate(inst)
	u := kernel.LZero() // the classes are in Type
	a, b := r.reify(args[1]), r.reify(args[2])
	pa, pb := r.poly(a), r.poly(b)
	if !pa.equal(pb) {
		e.tfail(st, pos, "ring could not prove the equation: its sides are\n  %s\nand\n  %s", r.show(pa), r.show(pb))
	}
	xs := kernel.App(preludeConst("List.Nil", u), A)
	for i := len(r.atoms) - 1; i >= 0; i-- {
		xs = kernel.App(preludeConst("List.Cons", u), A, r.atoms[i], xs)
	}
	refl := kernel.App(preludeConst("Eq.Refl", kernel.LNum(1)), boolType, pc("Bool.true"))
	return kernel.App(preludeConst(lemma), A, inst, a.expr(), b.expr(), xs, refl)
}

// atom returns the atom x: one of those already met if equal to it, by
// definition, as when their instances are reached by different paths.
func (r *ringRun) atom(x *kernel.Expr) *rexpr {
	for i, a := range r.atoms {
		if kernel.Equal(a, x) {
			return &rexpr{kind: "Atom", i: i}
		}
	}
	fx, xs := kernel.AppArgs(x)
	for i, a := range r.atoms {
		// Only terms with the same head: others could make the kernel
		// compute.
		fa, as := kernel.AppArgs(a)
		if fx.Kind() == kernel.KConst && fa.Kind() == kernel.KConst && fx.ConstName() == fa.ConstName() && len(as) == len(xs) && r.e.isDefEq(r.pos, a, x) {
			return &rexpr{kind: "Atom", i: i}
		}
	}
	r.atoms = append(r.atoms, x)
	return &rexpr{kind: "Atom", i: len(r.atoms) - 1}
}

// reify reads x as an expression: numerals, +, *, ^ by a literal, and in
// a ring - and negation; any other subterm is an atom. On Nat, the
// operators are the kernel's functions, and subtraction is an atom.
func (r *ringRun) reify(x *kernel.Expr) *rexpr {
	x = r.e.instantiate(x)
	if x.Kind() == kernel.KNatLit && r.nat {
		return &rexpr{kind: "Num", n: new(big.Int).Set(x.Nat())}
	}
	f, args := kernel.AppArgs(x)
	name := shortName(f)
	bin := func(kind string, a, b *kernel.Expr) *rexpr {
		return &rexpr{kind: kind, a: r.reify(a), b: r.reify(b)}
	}
	pow := func(a, n *kernel.Expr) *rexpr {
		if n = r.e.instantiate(n); isPrelude(n, "Nat.Zero") {
			n = kernel.NatLitU(0)
		}
		if n.Kind() == kernel.KNatLit {
			return &rexpr{kind: "Pow", a: r.reify(a), n: new(big.Int).Set(n.Nat())}
		}
		return nil
	}
	switch n := len(args); {
	case name == "OfNat.ofNat" && n == 3:
		if v := r.e.instantiate(args[2]); v.Kind() == kernel.KNatLit {
			return &rexpr{kind: "Num", n: new(big.Int).Set(v.Nat())}
		}
	case name == "Add.add" && n == 4:
		return bin("Add", args[2], args[3])
	case name == "Mul.mul" && n == 4:
		return bin("Mul", args[2], args[3])
	case name == "Pow.pow" && n == 4:
		if p := pow(args[2], args[3]); p != nil {
			return p
		}
	case name == "Sub.sub" && n == 4 && r.ring:
		return bin("Sub", args[2], args[3])
	case name == "Neg.neg" && n == 3 && r.ring:
		return &rexpr{kind: "Neg", a: r.reify(args[2])}
	case r.nat && isPrelude(f, "Nat.Add") && n == 2:
		return bin("Add", args[0], args[1])
	case r.nat && isPrelude(f, "Nat.Mul") && n == 2:
		return bin("Mul", args[0], args[1])
	case r.nat && isPrelude(f, "Nat.Pow") && n == 2:
		if p := pow(args[0], args[1]); p != nil {
			return p
		}
	case r.nat && isPrelude(f, "Nat.Succ") && n == 1:
		return &rexpr{kind: "Add", a: r.reify(args[0]), b: &rexpr{kind: "Num", n: bigInt(1)}}
	case isPrelude(f, "Int.OfNat") && n == 1 && r.e.isDefEq(r.pos, r.A, intType()):
		// A numeral of Int, as the kernel writes it.
		if v := r.e.instantiate(args[0]); v.Kind() == kernel.KNatLit {
			return &rexpr{kind: "Num", n: new(big.Int).Set(v.Nat())}
		}
	case r.nat && isPrelude(f, "Nat.Zero") && n == 0:
		return &rexpr{kind: "Num", n: bigInt(0)}
	}
	return r.atom(x)
}

// rpoly is a polynomial over the atoms, in a ring: monomials, by their
// sorted atom indices, with their coefficients.
type rpoly map[string]*big.Int

func monoKey(vs []int) string {
	var b strings.Builder
	for _, v := range vs {
		fmt.Fprintf(&b, "%d,", v)
	}
	return b.String()
}

func keyVars(k string) []int {
	var vs []int
	for _, f := range strings.Split(strings.TrimSuffix(k, ","), ",") {
		if f != "" {
			var v int
			fmt.Sscan(f, &v)
			vs = append(vs, v)
		}
	}
	return vs
}

func (p rpoly) add(q rpoly, sign int64) rpoly {
	out := rpoly{}
	for k, c := range p {
		out[k] = new(big.Int).Set(c)
	}
	for k, c := range q {
		d := new(big.Int).Mul(c, bigInt(sign))
		if o, ok := out[k]; ok {
			d.Add(d, o)
		}
		out[k] = d
	}
	for k, c := range out {
		if c.Sign() == 0 {
			delete(out, k)
		}
	}
	return out
}

func (p rpoly) mul(q rpoly) rpoly {
	out := rpoly{}
	for k1, c1 := range p {
		for k2, c2 := range q {
			vs := append(keyVars(k1), keyVars(k2)...)
			slices.Sort(vs)
			k := monoKey(vs)
			c := new(big.Int).Mul(c1, c2)
			if o, ok := out[k]; ok {
				c.Add(c, o)
			}
			out[k] = c
		}
	}
	for k, c := range out {
		if c.Sign() == 0 {
			delete(out, k)
		}
	}
	return out
}

func (p rpoly) equal(q rpoly) bool {
	return len(p.add(q, -1)) == 0
}

// poly computes the polynomial of x.
func (r *ringRun) poly(x *rexpr) rpoly {
	switch x.kind {
	case "Atom":
		return rpoly{monoKey([]int{x.i}): bigInt(1)}
	case "Num":
		if x.n.Sign() == 0 {
			return rpoly{}
		}
		return rpoly{"": new(big.Int).Set(x.n)}
	case "Add":
		return r.poly(x.a).add(r.poly(x.b), 1)
	case "Sub":
		return r.poly(x.a).add(r.poly(x.b), -1)
	case "Neg":
		return rpoly{}.add(r.poly(x.a), -1)
	case "Mul":
		return r.poly(x.a).mul(r.poly(x.b))
	case "Pow":
		p := rpoly{"": bigInt(1)}
		a := r.poly(x.a)
		for range x.n.Int64() {
			p = p.mul(a)
		}
		return p
	}
	panic("ring: unknown expression")
}

// show prints a polynomial over the user's atoms.
func (r *ringRun) show(p rpoly) string {
	keys := slices.Collect(func(yield func(string) bool) {
		for k := range p {
			if !yield(k) {
				return
			}
		}
	})
	slices.SortFunc(keys, func(a, b string) int { return slices.Compare(keyVars(a), keyVars(b)) })
	var terms []string
	for _, k := range keys {
		c := p[k]
		var fs []string
		vs := keyVars(k)
		for i := 0; i < len(vs); {
			j := i
			for j < len(vs) && vs[j] == vs[i] {
				j++
			}
			s := r.e.str(r.atoms[vs[i]])
			if strings.ContainsAny(s, " +-*") {
				s = "(" + s + ")"
			}
			if j-i > 1 {
				s += fmt.Sprintf("^%d", j-i)
			}
			fs = append(fs, s)
			i = j
		}
		abs := new(big.Int).Abs(c)
		t := strings.Join(fs, "*")
		switch {
		case t == "":
			t = abs.String()
		case abs.Cmp(bigInt(1)) != 0:
			t = abs.String() + "*" + t
		}
		switch {
		case len(terms) == 0 && c.Sign() < 0:
			terms = append(terms, "-"+t)
		case len(terms) == 0:
			terms = append(terms, t)
		case c.Sign() < 0:
			terms = append(terms, "- "+t)
		default:
			terms = append(terms, "+ "+t)
		}
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " ")
}
