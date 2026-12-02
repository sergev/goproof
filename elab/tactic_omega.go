package elab

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// omega (§7.8) refutes the hypotheses and the negated target, as linear
// facts over the integers, by Fourier–Motzkin elimination with
// tightening. The certificate it finds is checked by the prelude's
// CheckSound (omega.gp), whose Check the kernel evaluates.

// maxOmegaFacts bounds the facts of one elimination.
const maxOmegaFacts = 2000

// oterm mirrors the prelude's Term.
type oterm struct {
	kind string // Atom, Lit, Plus, Minus, Opp, Times, TimesR
	atom int
	val  *big.Int     // of Lit, Times, TimesR
	lit  *kernel.Expr // the literal, as written
	a, b *oterm
}

// olin mirrors the prelude's Lin, with the same lengths of coefficient
// lists, which Tight compares.
type olin struct {
	c  *big.Int
	cs []*big.Int
}

// ofact is a fact: NonNeg(t.Denote(xs)), with its proof given xs.
type ofact struct {
	t     *oterm
	proof func(xs *kernel.Expr) *kernel.Expr
}

// ohyp is a hypothesis to read: a proposition and its proof.
type ohyp struct {
	prop  *kernel.Expr
	proof func(xs *kernel.Expr) *kernel.Expr
}

type omegaRun struct {
	e       *elab
	st      *proofState
	pos     syntax.Pos
	atoms   []*kernel.Expr // Int-valued
	sides   map[int][]ohyp // side facts of atoms, as of Nat subtraction
	touched []int          // atoms met since the last read
	path    []string       // the case splits that led to the current case
}

func bigInt(n int64) *big.Int { return big.NewInt(n) }

// Kernel terms.
func pc(n string) *kernel.Expr { return preludeConst(n) }

func intType() *kernel.Expr { return pc("Int") }

func natLit(n *big.Int) *kernel.Expr { return kernel.NatLit(new(big.Int).Set(n)) }

func intLit(n *big.Int) *kernel.Expr {
	if n.Sign() >= 0 {
		return kernel.App(pc("Int.OfNat"), natLit(n))
	}
	m := new(big.Int).Neg(n)
	m.Sub(m, bigInt(1))
	return kernel.App(pc("Int.NegSucc"), natLit(m))
}

func listOf(A *kernel.Expr, xs []*kernel.Expr) *kernel.Expr {
	l := kernel.App(preludeConst("List.Nil", kernel.LZero()), A)
	for i := len(xs) - 1; i >= 0; i-- {
		l = kernel.App(preludeConst("List.Cons", kernel.LZero()), A, xs[i], l)
	}
	return l
}

func (t *oterm) expr() *kernel.Expr {
	switch t.kind {
	case "Atom":
		return kernel.App(pc("Term.Atom"), natLit(bigInt(int64(t.atom))))
	case "Lit":
		return kernel.App(pc("Term.Lit"), t.lit)
	case "Plus", "Minus":
		return kernel.App(pc("Term."+t.kind), t.a.expr(), t.b.expr())
	case "Opp":
		return kernel.App(pc("Term.Opp"), t.a.expr())
	case "Times":
		return kernel.App(pc("Term.Times"), t.lit, t.a.expr())
	case "TimesR":
		return kernel.App(pc("Term.TimesR"), t.a.expr(), t.lit)
	}
	panic("omega: unknown term")
}

func litTerm(n *big.Int) *oterm { return &oterm{kind: "Lit", val: n, lit: intLit(n)} }

// Linear combinations, as Linear computes them.
func addCs(as, bs []*big.Int) []*big.Int {
	n := max(len(as), len(bs))
	out := make([]*big.Int, n)
	for i := range out {
		switch {
		case i >= len(as):
			out[i] = bs[i]
		case i >= len(bs):
			out[i] = as[i]
		default:
			out[i] = new(big.Int).Add(as[i], bs[i])
		}
	}
	return out
}

func scaleCs(k *big.Int, as []*big.Int) []*big.Int {
	out := make([]*big.Int, len(as))
	for i, a := range as {
		out[i] = new(big.Int).Mul(k, a)
	}
	return out
}

func (p olin) add(q olin) olin {
	return olin{new(big.Int).Add(p.c, q.c), addCs(p.cs, q.cs)}
}

func (p olin) scale(k *big.Int) olin {
	return olin{new(big.Int).Mul(k, p.c), scaleCs(k, p.cs)}
}

func (t *oterm) linear() olin {
	minus1 := bigInt(-1)
	switch t.kind {
	case "Atom":
		cs := make([]*big.Int, t.atom+1)
		for i := range cs {
			cs[i] = bigInt(0)
		}
		cs[t.atom] = bigInt(1)
		return olin{bigInt(0), cs}
	case "Lit":
		return olin{t.val, nil}
	case "Plus":
		return t.a.linear().add(t.b.linear())
	case "Minus":
		return t.a.linear().add(t.b.linear().scale(minus1))
	case "Opp":
		return t.a.linear().scale(minus1)
	case "Times", "TimesR":
		return t.a.linear().scale(t.val)
	}
	panic("omega: unknown term")
}

// atomOf returns the atom of the Int term x.
func (o *omegaRun) atomOf(x *kernel.Expr) *oterm {
	for i, a := range o.atoms {
		if kernel.Equal(a, x) {
			o.touched = append(o.touched, i)
			return &oterm{kind: "Atom", atom: i}
		}
	}
	o.atoms = append(o.atoms, x)
	o.touched = append(o.touched, len(o.atoms)-1)
	return &oterm{kind: "Atom", atom: len(o.atoms) - 1}
}

// side adds a side fact to the atom t, once.
func (o *omegaRun) side(t *oterm, h ohyp) {
	if len(o.sides[t.atom]) < 2 {
		o.sides[t.atom] = append(o.sides[t.atom], h)
	}
}

// intValue returns the value of an Int or Nat literal x, or nil.
func intValue(x *kernel.Expr) *big.Int {
	if x.Kind() == kernel.KNatLit {
		return new(big.Int).Set(x.Nat())
	}
	f, args := kernel.AppArgs(x)
	switch {
	case isPrelude(f, "OfNat.ofNat") && len(args) == 3:
		return intValue(args[2])
	case isPrelude(f, "Int.OfNat") && len(args) == 1:
		return intValue(args[0])
	case isPrelude(f, "Int.NegSucc") && len(args) == 1:
		if v := intValue(args[0]); v != nil {
			v.Add(v, bigInt(1))
			return v.Neg(v)
		}
	case isPrelude(f, "Nat.Zero"):
		return bigInt(0)
	}
	return nil
}

// reify reads the Int expression x as a term.
func (o *omegaRun) reify(x *kernel.Expr) *oterm {
	x = o.e.instantiate(x)
	f, args := kernel.AppArgs(x)
	name := shortName(f)
	n := len(args)
	switch {
	case isPrelude(f, "Int.OfNat") && n == 1:
		if v := intValue(args[0]); v != nil {
			return &oterm{kind: "Lit", val: v, lit: x}
		}
		return o.reifyNat(args[0])
	case name == "OfNat.ofNat" && n == 3 || isPrelude(f, "Int.NegSucc") && n == 1:
		if v := intValue(x); v != nil {
			return &oterm{kind: "Lit", val: v, lit: x}
		}
	case name == "Add.add" && n == 4:
		return &oterm{kind: "Plus", a: o.reify(args[2]), b: o.reify(args[3])}
	case name == "Int.Add" && n == 2:
		return &oterm{kind: "Plus", a: o.reify(args[0]), b: o.reify(args[1])}
	case name == "Sub.sub" && n == 4:
		return &oterm{kind: "Minus", a: o.reify(args[2]), b: o.reify(args[3])}
	case name == "Int.Sub" && n == 2:
		return &oterm{kind: "Minus", a: o.reify(args[0]), b: o.reify(args[1])}
	case name == "Neg.neg" && n == 3:
		return &oterm{kind: "Opp", a: o.reify(args[2])}
	case name == "Int.Neg" && n == 1:
		return &oterm{kind: "Opp", a: o.reify(args[0])}
	case name == "Mul.mul" && n == 4, name == "Int.Mul" && n == 2:
		a, b := args[n-2], args[n-1]
		if v := intValue(a); v != nil {
			return &oterm{kind: "Times", val: v, lit: a, a: o.reify(b)}
		}
		if v := intValue(b); v != nil {
			return &oterm{kind: "TimesR", val: v, lit: b, a: o.reify(a)}
		}
	}
	return o.atomOf(x)
}

// reifyNat reads the Nat expression x as a term for Int.OfNat(x).
func (o *omegaRun) reifyNat(x *kernel.Expr) *oterm {
	x = o.e.instantiate(x)
	if v := intValue(x); v != nil {
		return &oterm{kind: "Lit", val: v, lit: kernel.App(pc("Int.OfNat"), x)}
	}
	f, args := kernel.AppArgs(x)
	ofNat := func(y *kernel.Expr) *kernel.Expr { return kernel.App(pc("Int.OfNat"), y) }
	switch {
	case isPrelude(f, "Nat.Add") && len(args) == 2:
		return &oterm{kind: "Plus", a: o.reifyNat(args[0]), b: o.reifyNat(args[1])}
	case isPrelude(f, "Nat.Succ") && len(args) == 1:
		return &oterm{kind: "Plus", a: o.reifyNat(args[0]), b: litTerm(bigInt(1))}
	case isPrelude(f, "Nat.Mul") && len(args) == 2:
		if v := intValue(args[0]); v != nil {
			return &oterm{kind: "Times", val: v, lit: ofNat(args[0]), a: o.reifyNat(args[1])}
		}
		if v := intValue(args[1]); v != nil {
			return &oterm{kind: "TimesR", val: v, lit: ofNat(args[1]), a: o.reifyNat(args[0])}
		}
	case isPrelude(f, "Nat.Sub") && len(args) == 2:
		t := o.natAtom(x)
		if len(o.sides[t.atom]) == 1 {
			m, k := args[0], args[1]
			o.side(t, ohyp{
				prop:  o.e.inferType(o.pos, kernel.App(pc("Nat.NatSubCases"), m, k)),
				proof: func(*kernel.Expr) *kernel.Expr { return kernel.App(pc("Nat.NatSubCases"), m, k) },
			})
		}
		return t
	case (isPrelude(f, "Nat.Div") || isPrelude(f, "Nat.Mod")) && len(args) == 2:
		if v := intValue(args[1]); v != nil && v.Sign() > 0 {
			t := o.natAtom(x)
			if len(o.sides[t.atom]) == 1 {
				y, k := args[0], args[1]
				pos := kernel.App(preludeConst("Eq.Refl", kernel.LNum(1)), boolType, pc("Bool.true"))
				p := kernel.App(pc("Nat.NatDivMod"), y, k, pos)
				o.side(t, ohyp{prop: o.e.inferType(o.pos, p), proof: func(*kernel.Expr) *kernel.Expr { return p }})
			}
			return t
		}
	}
	return o.natAtom(x)
}

// natAtom returns the atom Int.OfNat(x), with the fact that it is not
// negative.
func (o *omegaRun) natAtom(x *kernel.Expr) *oterm {
	t := o.atomOf(kernel.App(pc("Int.OfNat"), x))
	if len(o.sides[t.atom]) == 0 {
		o.side(t, ohyp{
			prop:  kernel.App(pc("NonNeg"), kernel.App(pc("Int.OfNat"), x)),
			proof: func(*kernel.Expr) *kernel.Expr { return kernel.App(pc("NonNeg.Mk"), x) },
		})
	}
	return t
}

// ocase is the state of one case of the case splits: the facts, and the
// hypotheses still to read.
type ocase struct {
	facts   []ofact
	pending []ohyp
	splits  []ohyp       // disjunctions, split when the facts do not suffice
	sided   map[int]bool // atoms whose side facts are read
}

// refute returns a proof of False from the hypotheses of b, given xs, or
// reports a failure.
func (o *omegaRun) refute(b ocase) func(xs *kernel.Expr) *kernel.Expr {
	e := o.e
	if b.sided == nil {
		b.sided = map[int]bool{}
	}
	for len(b.pending) > 0 {
		h := b.pending[0]
		b.pending = b.pending[1:]
		o.touched = nil
		if p := o.read(&b, h); p != nil {
			return p
		}
		for _, a := range o.touched {
			if !b.sided[a] {
				b.sided[a] = true
				b.pending = append(b.pending, o.sides[a]...)
			}
		}
	}
	if cert := o.search(b.facts); cert != nil {
		return o.proof(b.facts, cert)
	}
	if len(b.splits) == 0 {
		var fs []string
		for _, f := range b.facts {
			fs = append(fs, o.show(f.t.linear()))
		}
		var notes []string
		if e.c.conf.Verbose {
			notes = append(notes, o.path...)
			for _, f := range fs {
				notes = append(notes, "fact: "+f)
			}
			if len(notes) > maxVerboseNotes {
				notes = append(notes[:maxVerboseNotes], fmt.Sprintf("… and %d more", len(notes)-maxVerboseNotes))
			}
		}
		o.failNotes(notes, "omega could not prove the goal from the facts: %s", strings.Join(fs, ", "))
	}
	d := b.splits[0]
	b.splits = b.splits[1:]
	_, args := kernel.AppArgs(e.instantiate(d.prop))
	cases := func(prop *kernel.Expr, which string) (*kernel.Expr, func(xs *kernel.Expr) *kernel.Expr) {
		o.path = append(o.path, fmt.Sprintf("case %s of %s: %s", which, e.str(e.instantiate(d.prop)), e.str(e.instantiate(prop))))
		defer func() { o.path = o.path[:len(o.path)-1] }()
		x := kernel.NewLocal("h", kernel.BDefault, prop)
		nb := ocase{facts: append([]ofact{}, b.facts...), splits: append([]ohyp{}, b.splits...), sided: map[int]bool{}}
		for a := range b.sided {
			nb.sided[a] = true
		}
		nb.pending = []ohyp{{prop, func(*kernel.Expr) *kernel.Expr { return x }}}
		return x, o.refute(nb)
	}
	xa, pa := cases(args[0], "left")
	xb, pb := cases(args[1], "right")
	return func(xs *kernel.Expr) *kernel.Expr {
		f := kernel.LamOver([]*kernel.Expr{xa}, pa(xs))
		g := kernel.LamOver([]*kernel.Expr{xb}, pb(xs))
		return kernel.App(pc("OrElim"), args[0], args[1], d.proof(xs), f, g)
	}
}

// show prints a linear fact over the atoms.
func (o *omegaRun) show(l olin) string {
	var b strings.Builder
	for i, c := range l.cs {
		if c.Sign() == 0 {
			continue
		}
		if b.Len() > 0 {
			b.WriteString(" + ")
		}
		if c.Cmp(bigInt(1)) != 0 {
			fmt.Fprintf(&b, "%s*", c)
		}
		b.WriteString(o.e.str(o.atoms[i]))
	}
	if l.c.Sign() != 0 || b.Len() == 0 {
		if b.Len() > 0 {
			b.WriteString(" + ")
		}
		b.WriteString(l.c.String())
	}
	b.WriteString(" >= 0")
	return b.String()
}

// read reads the hypothesis h into b: as facts, as disjunctions to split,
// or as more hypotheses. It returns a proof of False if h is one.
func (o *omegaRun) read(b *ocase, h ohyp) func(xs *kernel.Expr) *kernel.Expr {
	e := o.e
	p := e.instantiate(h.prop)
	f, args := kernel.AppArgs(p)
	fact := func(t *oterm, proof func(xs *kernel.Expr) *kernel.Expr) {
		b.facts = append(b.facts, ofact{t, proof})
	}
	push := func(prop *kernel.Expr, proof func(xs *kernel.Expr) *kernel.Expr) {
		b.pending = append(b.pending, ohyp{prop, proof})
	}
	isInt := func(A *kernel.Expr) bool { return e.isDefEq(o.pos, A, intType()) }
	isNat := func(A *kernel.Expr) bool { return e.isDefEq(o.pos, A, natType) }
	minus := func(x, y *oterm) *oterm { return &oterm{kind: "Minus", a: x, b: y} }
	plus1 := func(x *oterm) *oterm { return &oterm{kind: "Plus", a: x, b: litTerm(bigInt(1))} }
	ofNat := func(x *kernel.Expr) *kernel.Expr { return kernel.App(pc("Int.OfNat"), x) }
	switch {
	case isPrelude(p, "False"):
		return h.proof
	case isPrelude(f, "And") && len(args) == 2:
		push(args[0], func(xs *kernel.Expr) *kernel.Expr {
			return kernel.Proj(kernel.MkName(preludePath, "And"), 0, h.proof(xs))
		})
		push(args[1], func(xs *kernel.Expr) *kernel.Expr {
			return kernel.Proj(kernel.MkName(preludePath, "And"), 1, h.proof(xs))
		})
	case isPrelude(f, "Or") && len(args) == 2:
		b.splits = append(b.splits, ohyp{p, h.proof})
	case isPrelude(f, "NonNeg") && len(args) == 1:
		fact(o.reify(args[0]), h.proof)
	case (shortName(f) == "LE.le" || shortName(f) == "LT.lt") && len(args) == 4 && isInt(args[0]),
		isPrelude(f, "Int.Le") && len(args) == 2, isPrelude(f, "Int.Lt") && len(args) == 2:
		x, y := args[len(args)-2], args[len(args)-1]
		lhs := o.reify(x)
		if shortName(f) == "LT.lt" || isPrelude(f, "Int.Lt") {
			lhs = plus1(lhs)
		}
		fact(minus(o.reify(y), lhs), h.proof)
	case isPrelude(f, "Eq") && len(args) == 3 && isPrelude(args[2], "Bool.true"):
		// Nat: x <= y is Nat.Ble(x, y) == true.
		g, xy := kernel.AppArgs(e.instantiate(args[1]))
		if !isPrelude(g, "Nat.Ble") || len(xy) != 2 {
			return nil
		}
		x, y := xy[0], xy[1]
		fact(minus(o.reifyNat(y), o.reifyNat(x)), func(xs *kernel.Expr) *kernel.Expr {
			return kernel.App(pc("Nat.OfNatLe"), x, y, h.proof(xs))
		})
	case isPrelude(f, "Eq") && len(args) == 3 && (isInt(args[0]) || isNat(args[0])):
		x, y, proof := args[1], args[2], h.proof
		tx, ty := o.reify, o.reify
		if isNat(args[0]) {
			tx, ty = o.reifyNat, o.reifyNat
			nx, ny := x, y
			proof = func(xs *kernel.Expr) *kernel.Expr {
				return kernel.App(preludeConst("CongrArg", kernel.LNum(1), kernel.LNum(1)), natType, intType(), nx, ny, pc("Int.OfNat"), h.proof(xs))
			}
			x, y = ofNat(x), ofNat(y)
		}
		a, c := tx(args[1]), ty(args[2])
		xx, yy := x, y
		fact(minus(c, a), func(xs *kernel.Expr) *kernel.Expr { return kernel.App(pc("Int.EqNonNeg"), xx, yy, proof(xs)) })
		fact(minus(a, c), func(xs *kernel.Expr) *kernel.Expr {
			sym := kernel.App(preludeConst("Eq.Symm", kernel.LNum(1)), intType(), xx, yy, proof(xs))
			return kernel.App(pc("Int.EqNonNeg"), yy, xx, sym)
		})
	case isPrelude(f, "Not") && len(args) == 1:
		return o.readNot(b, args[0], h.proof)
	case p.Kind() == kernel.KPi && !p.Body().HasLooseBVars() && e.isProp(&syntax.Name{}, p.Type()) && e.isProp(&syntax.Name{}, p.Body()):
		if inst := o.decision(p.Type()); inst != nil {
			q := p.Body()
			b.splits = append(b.splits, ohyp{kernel.App(pc("Or"), kernel.App(pc("Not"), p.Type()), q), func(xs *kernel.Expr) *kernel.Expr {
				return kernel.App(pc("ImpCases"), p.Type(), q, inst, h.proof(xs))
			}})
		}
	}
	return nil
}

// readNot reads a hypothesis !q.
func (o *omegaRun) readNot(b *ocase, q *kernel.Expr, proof func(xs *kernel.Expr) *kernel.Expr) func(xs *kernel.Expr) *kernel.Expr {
	e := o.e
	q = e.instantiate(q)
	f, args := kernel.AppArgs(q)
	push := func(prop *kernel.Expr, pf func(xs *kernel.Expr) *kernel.Expr) {
		b.pending = append(b.pending, ohyp{prop, pf})
	}
	not := func(x *kernel.Expr) *kernel.Expr { return kernel.App(pc("Not"), x) }
	isInt := func(A *kernel.Expr) bool { return e.isDefEq(o.pos, A, intType()) }
	isNat := func(A *kernel.Expr) bool { return e.isDefEq(o.pos, A, natType) }
	switch {
	case isPrelude(q, "True"):
		return func(xs *kernel.Expr) *kernel.Expr { return kernel.App(proof(xs), pc("True.Intro")) }
	case isPrelude(f, "Not") && len(args) == 1:
		if inst := o.decision(args[0]); inst != nil {
			push(args[0], func(xs *kernel.Expr) *kernel.Expr { return kernel.App(pc("NotNotElim"), args[0], inst, proof(xs)) })
		}
	case isPrelude(f, "And") && len(args) == 2:
		if inst := o.decision(args[0]); inst != nil {
			b.splits = append(b.splits, ohyp{kernel.App(pc("Or"), not(args[0]), not(args[1])), func(xs *kernel.Expr) *kernel.Expr {
				return kernel.App(pc("NotAndOr"), args[0], args[1], inst, proof(xs))
			}})
		}
	case isPrelude(f, "Or") && len(args) == 2:
		push(kernel.App(pc("And"), not(args[0]), not(args[1])), func(xs *kernel.Expr) *kernel.Expr {
			return kernel.App(pc("NotOrAnd"), args[0], args[1], proof(xs))
		})
	case isPrelude(f, "Eq") && len(args) == 3 && isPrelude(args[2], "Bool.true"):
		g, xy := kernel.AppArgs(e.instantiate(args[1]))
		if isPrelude(g, "Nat.Ble") && len(xy) == 2 {
			// !(x <= y): y < x.
			x, y := xy[0], xy[1]
			lt := kernel.App(pc("Nat.NatLtOfNotLe"), x, y)
			push(e.inferType(o.pos, kernel.App(lt, kernel.NewLocal("h", kernel.BDefault, kernel.App(pc("Not"), q)))), func(xs *kernel.Expr) *kernel.Expr { return kernel.App(lt, proof(xs)) })
		}
	case isPrelude(f, "Eq") && len(args) == 3 && isNat(args[0]):
		x, y := args[1], args[2]
		ne := kernel.App(pc("Nat.NatNeCases"), x, y)
		prop := e.inferType(o.pos, kernel.App(ne, kernel.NewLocal("h", kernel.BDefault, kernel.App(pc("Not"), q))))
		b.splits = append(b.splits, ohyp{prop, func(xs *kernel.Expr) *kernel.Expr { return kernel.App(ne, proof(xs)) }})
	case isPrelude(f, "Eq") && len(args) == 3 && isInt(args[0]):
		x, y := args[1], args[2]
		ne := kernel.App(pc("Int.NeCases"), x, y)
		prop := e.inferType(o.pos, kernel.App(ne, kernel.NewLocal("h", kernel.BDefault, kernel.App(pc("Not"), q))))
		b.splits = append(b.splits, ohyp{prop, func(xs *kernel.Expr) *kernel.Expr { return kernel.App(ne, proof(xs)) }})
	default:
		// An Int comparison or NonNeg: not z >= 0 is -z - 1 >= 0.
		var fb ocase
		o.read(&fb, ohyp{q, nil})
		if len(fb.facts) != 1 || len(fb.pending) > 0 || len(fb.splits) > 0 {
			return nil
		}
		t := fb.facts[0].t
		nt := &oterm{kind: "Minus", a: &oterm{kind: "Opp", a: t}, b: litTerm(bigInt(1))}
		b.facts = append(b.facts, ofact{nt, func(xs *kernel.Expr) *kernel.Expr {
			z := kernel.App(pc("Term.Denote"), t.expr(), xs)
			return kernel.App(pc("Int.NotNonNeg"), z, proof(xs))
		}})
	}
	return nil
}

// decision returns an instance of Decidable[p], or nil.
func (o *omegaRun) decision(p *kernel.Expr) *kernel.Expr {
	mk := o.e.mark()
	_, inst, _ := o.e.resolveNow(o.pos, "Decidable", p)
	if inst == nil {
		o.e.undo(mk)
		return nil
	}
	return o.e.instantiate(inst)
}

// A certificate step, by fact numbers: originals first, then those the
// steps add, in order.
type ostep struct {
	tight bool
	i, j  int
	a, b  *big.Int // Comb
	g     *big.Int // Tight
	c     *big.Int
	cs    []*big.Int
}

type ocons struct {
	l  olin
	id int
}

// search finds a certificate that refutes the facts, or nil.
func (o *omegaRun) search(facts []ofact) []ostep {
	var steps []ostep
	next := len(facts)
	add := func(s ostep, l olin) ocons {
		steps = append(steps, s)
		next++
		return ocons{l, next - 1}
	}
	tighten := func(k ocons) ocons {
		g := new(big.Int)
		for _, c := range k.l.cs {
			g.GCD(nil, nil, g, new(big.Int).Abs(c))
		}
		if g.Sign() == 0 || g.Cmp(bigInt(1)) == 0 {
			return k
		}
		cs := make([]*big.Int, len(k.l.cs))
		for i, c := range k.l.cs {
			cs[i] = new(big.Int).Quo(c, g)
		}
		c := floorDiv(k.l.c, g)
		return add(ostep{tight: true, i: k.id, g: g, c: c, cs: cs}, olin{c, cs})
	}
	var set []ocons
	for i, f := range facts {
		set = append(set, tighten(ocons{f.t.linear(), i}))
	}
	refuted := func() *ocons {
		for i := range set {
			if isConst(set[i].l) && set[i].l.c.Sign() < 0 {
				return &set[i]
			}
		}
		return nil
	}
	for {
		if k := refuted(); k != nil {
			// The certificate ends with the refuted fact, and is never nil.
			if k.id != next-1 || len(steps) == 0 {
				add(ostep{i: k.id, j: k.id, a: bigInt(1), b: bigInt(0)}, k.l)
			}
			return steps
		}
		// The variable with the fewest new facts.
		best, bestCost := -1, 0
		for v := 0; v < len(o.atoms); v++ {
			np, nn := 0, 0
			for _, k := range set {
				if v < len(k.l.cs) {
					switch k.l.cs[v].Sign() {
					case 1:
						np++
					case -1:
						nn++
					}
				}
			}
			if np+nn == 0 {
				continue
			}
			if cost := np * nn; best < 0 || cost < bestCost {
				best, bestCost = v, cost
			}
		}
		if best < 0 {
			return nil
		}
		var pos, neg, rest []ocons
		for _, k := range set {
			s := 0
			if best < len(k.l.cs) {
				s = k.l.cs[best].Sign()
			}
			switch s {
			case 1:
				pos = append(pos, k)
			case -1:
				neg = append(neg, k)
			default:
				rest = append(rest, k)
			}
		}
		for _, p := range pos {
			for _, n := range neg {
				a := new(big.Int).Neg(n.l.cs[best])
				b := p.l.cs[best]
				l := p.l.scale(a).add(n.l.scale(b))
				k := tighten(add(ostep{i: p.id, j: n.id, a: a, b: b}, l))
				if isConst(k.l) && k.l.c.Sign() >= 0 {
					continue
				}
				rest = append(rest, k)
				if len(rest) > maxOmegaFacts {
					return nil
				}
			}
		}
		set = rest
	}
}

func isConst(l olin) bool {
	for _, c := range l.cs {
		if c.Sign() != 0 {
			return false
		}
	}
	return true
}

// floorDiv is ⌊a/b⌋ for b > 0.
func floorDiv(a, b *big.Int) *big.Int {
	q, m := new(big.Int).QuoRem(a, b, new(big.Int))
	if m.Sign() < 0 {
		q.Sub(q, bigInt(1))
	}
	return q
}

// proof builds CheckSound(steps, fs, xs, Eq.Refl, holds).
func (o *omegaRun) proof(facts []ofact, steps []ostep) func(xs *kernel.Expr) *kernel.Expr {
	return func(xs *kernel.Expr) *kernel.Expr {
		n := len(facts)
		var ks []*kernel.Expr
		for m, s := range steps {
			// The list holds the steps' facts, latest first, then the
			// original ones.
			at := func(id int) *kernel.Expr {
				if id < n {
					return natLit(bigInt(int64(m + id)))
				}
				return natLit(bigInt(int64(m - 1 - (id - n))))
			}
			if s.tight {
				var cs []*kernel.Expr
				for _, c := range s.cs {
					cs = append(cs, intLit(c))
				}
				ks = append(ks, kernel.App(pc("Step.Tight"), at(s.i), natLit(s.g), intLit(s.c), listOf(intType(), cs)))
			} else {
				ks = append(ks, kernel.App(pc("Step.Comb"), at(s.i), at(s.j), natLit(s.a), natLit(s.b)))
			}
		}
		linT := pc("Lin")
		var lins []*kernel.Expr
		for _, f := range facts {
			lins = append(lins, kernel.App(pc("Term.Linear"), f.t.expr()))
		}
		fs := listOf(linT, lins)
		holds := pc("True.Intro")
		for i := len(facts) - 1; i >= 0; i-- {
			f := facts[i]
			left := kernel.App(pc("Term.LinearFact"), f.t.expr(), xs, f.proof(xs))
			a := kernel.App(pc("NonNeg"), kernel.App(pc("Lin.Eval"), lins[i], xs))
			rest := listOf(linT, lins[i+1:])
			holds = kernel.App(pc("And.Mk"), a, kernel.App(pc("Holds"), rest, xs), left, holds)
		}
		refl := kernel.App(preludeConst("Eq.Refl", kernel.LNum(1)), boolType, pc("Bool.true"))
		return kernel.App(pc("CheckSound"), listOf(pc("Step"), ks), fs, xs, refl, holds)
	}
}

// omegaFailed is the panic of omega without a proof state.
type omegaFailed struct{}

// fail reports a failure: to the proof state, or by panicking with
// omegaFailed, for omegaProve.
func (o *omegaRun) fail(format string, args ...any) {
	o.failNotes(nil, format, args...)
}

// failNotes is fail with notes, as -v adds them.
func (o *omegaRun) failNotes(notes []string, format string, args ...any) {
	if o.st == nil {
		panic(omegaFailed{})
	}
	o.e.tfailNotes(o.st, o.pos, notes, format, args...)
}

// omegaTactic runs omega.
func (e *elab) omegaTactic(st *proofState, pos syntax.Pos) {
	g := st.goals[0]
	var hyps []*kernel.Expr
	for _, x := range g.scope {
		if x.fvar != nil && e.metaOf(x.fvar) == nil {
			hyps = append(hyps, x.fvar)
		}
	}
	var proof *kernel.Expr
	e.inGoal(g, func() { proof = e.omegaCore(st, pos, e.target(g), hyps, nil) })
	e.close(st, proof)
}

// omegaProve proves target from the hypotheses among locals by omega, or
// returns nil.
func (e *elab) omegaProve(pos syntax.Pos, target *kernel.Expr, locals []*kernel.Expr, extra [][2]*kernel.Expr) (proof *kernel.Expr) {
	mk := e.mark()
	// The locals are in the context of the metavariables of resolution.
	saved := e.scope
	e.scope = slices.Clone(e.scope)
	for _, x := range locals {
		if !slices.ContainsFunc(e.scope, func(b binding) bool { return b.fvar == x }) {
			e.scope = append(e.scope, binding{name: x.Name(), fvar: x})
		}
	}
	defer func() {
		e.scope = saved
		if r := recover(); r != nil {
			if _, ok := r.(omegaFailed); !ok {
				panic(r)
			}
			e.undo(mk)
			proof = nil
		}
	}()
	return e.omegaCore(nil, pos, target, locals, extra)
}

// omegaCore proves target from the propositions among locals, and the
// extra facts (proposition, proof), refuting them with its negation.
func (e *elab) omegaCore(st *proofState, pos syntax.Pos, target *kernel.Expr, locals []*kernel.Expr, extra [][2]*kernel.Expr) *kernel.Expr {
	o := &omegaRun{e: e, st: st, pos: pos, sides: map[int][]ohyp{}}
	target = e.instantiate(target)
	var b ocase
	for _, h := range locals {
		ty := e.instantiate(h.Type())
		if !e.isProp(&syntax.Name{}, ty) {
			continue
		}
		b.pending = append(b.pending, ohyp{ty, func(*kernel.Expr) *kernel.Expr { return h }})
	}
	for _, x := range extra {
		pf := x[1]
		b.pending = append(b.pending, ohyp{x[0], func(*kernel.Expr) *kernel.Expr { return pf }})
	}
	var np, inst *kernel.Expr
	if !isPrelude(target, "False") {
		inst = o.decision(target)
		if inst == nil {
			o.fail("omega: the target %s is not a decidable proposition", e.str(target))
		}
		np = kernel.NewLocal("h", kernel.BDefault, kernel.App(pc("Not"), target))
		b.pending = append(b.pending, ohyp{np.Type(), func(*kernel.Expr) *kernel.Expr { return np }})
	}
	refute := o.refute(b)
	proof := refute(listOf(intType(), o.atoms))
	if np != nil {
		proof = kernel.App(pc("ByContra"), target, inst, kernel.LamOver([]*kernel.Expr{np}, proof))
	}
	return proof
}
