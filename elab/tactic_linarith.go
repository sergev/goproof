package elab

import (
	"math/big"

	"goproof/kernel"
	"goproof/syntax"
)

// linarith (§7.8) refutes linear facts over a linearly ordered field.
// Each fact is 0 <= e or 0 < e, with its proof from a hypothesis or the
// negated target (linarith.gp); Fourier–Motzkin elimination, over the
// field, finds non-negative multiples of them whose sum is a constant c
// that contradicts them. The proof sums the multiples (NumMulNonneg,
// AddNonneg, …), ring proves that the sum is c, and NotNonnegNeg,
// NotPosNeg, or LtIrrefl refutes it.

// maxLinarithFacts bounds the facts of one elimination.
const maxLinarithFacts = 2000

// lfact is a fact 0 <= e, or 0 < e if strict, with its proof, and e as a
// linear form over the atoms.
type lfact struct {
	e      *kernel.Expr
	strict bool
	proof  *kernel.Expr
	lin    olin
}

type linRun struct {
	e       *elab
	st      *proofState
	pos     syntax.Pos
	K, inst *kernel.Expr
	atoms   []*kernel.Expr
	facts   []lfact
}

func (e *elab) linarithTactic(st *proofState, t *syntax.Linarith) {
	g := st.goals[0]
	var proof *kernel.Expr
	e.inGoal(g, func() {
		var extra []*kernel.Expr
		for _, x := range t.Facts {
			h, _ := e.elab(x, nil)
			extra = append(extra, e.instantiate(h))
		}
		proof = e.linarith(st, t.Pos(), e.instantiate(e.target(g)), extra)
	})
	e.close(st, proof)
}

// cmp reads p as a comparison a < b, a <= b, or a == b: its kind, "<",
// "<=", or "==", its type, and its sides.
func (e *elab) cmp(p *kernel.Expr) (string, *kernel.Expr, *kernel.Expr, *kernel.Expr) {
	f, args := kernel.AppArgs(p)
	switch {
	case shortName(f) == "LT.lt" && len(args) == 4:
		return "<", args[0], args[2], args[3]
	case shortName(f) == "LE.le" && len(args) == 4:
		return "<=", args[0], args[2], args[3]
	case isPrelude(f, "Eq") && len(args) == 3:
		return "==", args[0], args[1], args[2]
	}
	return "", nil, nil, nil
}

// linarith proves target, or False, from the hypotheses in scope and the
// proofs extra.
func (e *elab) linarith(st *proofState, pos syntax.Pos, target *kernel.Expr, extra []*kernel.Expr) *kernel.Expr {
	l := &linRun{e: e, st: st, pos: pos}
	// The field: of the target, or of the first hypothesis that compares.
	kind, K, a, b := e.cmp(target)
	var hyps []*kernel.Expr
	for _, x := range e.scope {
		if x.fvar != nil && e.metaOf(x.fvar) == nil && e.isProp(&syntax.Name{}, x.fvar.Type()) {
			hyps = append(hyps, x.fvar)
		}
	}
	hyps = append(hyps, extra...)
	candidates := []*kernel.Expr{K}
	for _, h := range hyps {
		_, A, _, _ := e.cmp(e.negated(e.instantiate(e.inferType(pos, h))))
		candidates = append(candidates, A)
	}
	for _, A := range candidates {
		if A == nil || l.inst != nil {
			continue
		}
		mk := e.mark()
		if _, inst, _ := e.resolveNow(pos, "LinearOrderedField", A); inst != nil {
			l.K, l.inst = A, e.instantiate(inst)
		} else {
			e.undo(mk)
		}
	}
	if l.inst == nil {
		e.tfail(st, pos, "linarith: no comparison in a linearly ordered field among the target and the hypotheses")
	}
	for _, h := range hyps {
		l.read(h, e.instantiate(e.inferType(pos, h)))
	}
	refute := func(extra *kernel.Expr) *kernel.Expr {
		saved := len(l.facts)
		defer func() { l.facts = l.facts[:saved] }()
		if extra != nil {
			l.read(extra, extra.Type())
		}
		return l.refute()
	}
	if kind != "" && !e.isDefEq(pos, K, l.K) {
		kind = ""
	}
	lemma := func(name string, args ...*kernel.Expr) *kernel.Expr {
		return kernel.App(pc(name), append([]*kernel.Expr{l.K, l.inst}, args...)...)
	}
	byContra := func(prop *kernel.Expr) *kernel.Expr {
		h := kernel.NewLocal("h", kernel.BDefault, prop)
		return kernel.LamOver([]*kernel.Expr{h}, refute(h))
	}
	switch {
	case isPrelude(target, "False"):
		return refute(nil)
	case kind == "<":
		return lemma("LtByContra", a, b, byContra(l.le(b, a)))
	case kind == "<=":
		return lemma("LeByContra", a, b, byContra(l.lt(b, a)))
	case kind == "==":
		return lemma("EqByContra", a, b, byContra(l.lt(b, a)), byContra(l.lt(a, b)))
	}
	e.tfail(st, pos, "linarith: the target %s is not a comparison in %s", e.str(target), e.str(l.K))
	return nil
}

// negated returns q for a hypothesis !q, and p otherwise.
func (e *elab) negated(p *kernel.Expr) *kernel.Expr {
	if f, args := kernel.AppArgs(p); isPrelude(f, "Not") && len(args) == 1 {
		return args[0]
	}
	return p
}

// le and lt build a <= b and a < b in K.
func (l *linRun) le(a, b *kernel.Expr) *kernel.Expr {
	t, _ := l.e.classCall(l.pos, "LE.le", propType, a, b)
	return t
}

func (l *linRun) lt(a, b *kernel.Expr) *kernel.Expr {
	t, _ := l.e.classCall(l.pos, "LT.lt", propType, a, b)
	return t
}

func (l *linRun) lemma(name string, args ...*kernel.Expr) *kernel.Expr {
	return kernel.App(pc(name), append([]*kernel.Expr{l.K, l.inst}, args...)...)
}

// read adds the facts of the hypothesis h of type p, if it compares
// elements of K.
func (l *linRun) read(h, p *kernel.Expr) {
	e := l.e
	p = e.instantiate(p)
	if f, args := kernel.AppArgs(p); isPrelude(f, "Not") && len(args) == 1 {
		kind, A, a, b := e.cmp(e.instantiate(args[0]))
		if A == nil || !e.isDefEq(l.pos, A, l.K) {
			return
		}
		switch kind {
		case "<":
			l.read(l.lemma("LeOfNotLt", a, b, h), l.le(b, a))
		case "<=":
			l.read(l.lemma("LtOfNotLe", a, b, h), l.lt(b, a))
		}
		return
	}
	kind, A, a, b := e.cmp(p)
	if A == nil || !e.isDefEq(l.pos, A, l.K) {
		return
	}
	switch kind {
	case "<=":
		l.add(l.lemma("SubNonneg", a, b, h))
	case "<":
		l.add(l.lemma("SubPos", a, b, h))
	case "==":
		l.add(l.lemma("EqSubNonneg", a, b, h))
		sym := kernel.App(preludeConst("Eq.Symm", kernel.LNum(1)), l.K, a, b, h)
		l.add(l.lemma("EqSubNonneg", b, a, sym))
	}
}

// add adds the fact that proof proves, 0 <= e or 0 < e.
func (l *linRun) add(proof *kernel.Expr) {
	ty := l.e.instantiate(l.e.inferType(l.pos, proof))
	kind, _, _, e := l.e.cmp(ty)
	l.facts = append(l.facts, lfact{e: e, strict: kind == "<", proof: proof, lin: l.linear(e)})
}

// linear reads x as a linear form with integer coefficients over the
// atoms. A quotient by a positive numeral is an atom y, with the facts
// that k*y == x.
func (l *linRun) linear(x *kernel.Expr) olin {
	e := l.e
	x = e.instantiate(x)
	f, args := kernel.AppArgs(x)
	n := len(args)
	num := func(t *kernel.Expr) *big.Int { return e.numeralValue(t) }
	switch name := shortName(f); {
	case name == "OfNat.ofNat" && n == 3:
		if v := num(x); v != nil {
			return olin{v, nil}
		}
	case name == "Add.add" && n == 4:
		return l.linear(args[2]).add(l.linear(args[3]))
	case name == "Sub.sub" && n == 4:
		return l.linear(args[2]).add(l.linear(args[3]).scale(bigInt(-1)))
	case name == "Neg.neg" && n == 3:
		return l.linear(args[2]).scale(bigInt(-1))
	case name == "Mul.mul" && n == 4:
		if v := num(args[2]); v != nil {
			return l.linear(args[3]).scale(v)
		}
		if v := num(args[3]); v != nil {
			return l.linear(args[2]).scale(v)
		}
	case name == "Div.div" && n == 4:
		if v := num(args[3]); v != nil && v.Sign() > 0 {
			i, fresh := l.atom(x)
			if fresh {
				// k * (y / k) == y, both ways.
				k := new(big.Int).Sub(v, bigInt(1))
				eq := l.lemma("NumMulDiv", natLit(k), args[2])
				kn, _ := e.classCall(l.pos, "OfNat.ofNat", l.K, natLit(v))
				ky, _ := e.classCall(l.pos, "Mul.mul", nil, kn, x)
				y := args[2]
				l.add(l.lemma("EqSubNonneg", ky, y, eq))
				l.add(l.lemma("EqSubNonneg", y, ky, kernel.App(preludeConst("Eq.Symm", kernel.LNum(1)), l.K, ky, y, eq)))
			}
			return unitLin(i)
		}
	}
	i, _ := l.atom(x)
	return unitLin(i)
}

func unitLin(i int) olin {
	cs := make([]*big.Int, i+1)
	for j := range cs {
		cs[j] = bigInt(0)
	}
	cs[i] = bigInt(1)
	return olin{bigInt(0), cs}
}

// atom returns the index of the atom x, and whether it is new: atoms
// with the same head that are equal by definition are one.
func (l *linRun) atom(x *kernel.Expr) (int, bool) {
	for i, a := range l.atoms {
		if kernel.Equal(a, x) {
			return i, false
		}
	}
	fx, xs := kernel.AppArgs(x)
	for i, a := range l.atoms {
		fa, as := kernel.AppArgs(a)
		if fx.Kind() == kernel.KConst && fa.Kind() == kernel.KConst && fx.ConstName() == fa.ConstName() && len(as) == len(xs) && l.e.isDefEq(l.pos, a, x) {
			return i, false
		}
	}
	l.atoms = append(l.atoms, x)
	return len(l.atoms) - 1, true
}

// lcons is a fact of the elimination: a linear form, whether it is
// strict, and its multipliers of the facts.
type lcons struct {
	lin    olin
	strict bool
	mult   []*big.Int
}

// refute finds multipliers of the facts that sum to a contradiction, and
// proves False from them.
func (l *linRun) refute() *kernel.Expr {
	var set []lcons
	for i, f := range l.facts {
		m := make([]*big.Int, len(l.facts))
		for j := range m {
			m[j] = bigInt(0)
		}
		m[i] = bigInt(1)
		set = append(set, lcons{f.lin, f.strict, m})
	}
	contradiction := func(k lcons) bool {
		return isConst(k.lin) && (k.lin.c.Sign() < 0 || k.lin.c.Sign() == 0 && k.strict)
	}
	for {
		l.e.c.poll()
		for _, k := range set {
			if contradiction(k) {
				return l.proof(k)
			}
		}
		best, bestCost := -1, 0
		for v := range len(l.atoms) {
			np, nn := 0, 0
			for _, k := range set {
				switch coef(k.lin, v).Sign() {
				case 1:
					np++
				case -1:
					nn++
				}
			}
			if np+nn > 0 && (best < 0 || np*nn < bestCost) {
				best, bestCost = v, np*nn
			}
		}
		if best < 0 {
			l.fail()
		}
		var posv, negv, rest []lcons
		for _, k := range set {
			switch coef(k.lin, best).Sign() {
			case 1:
				posv = append(posv, k)
			case -1:
				negv = append(negv, k)
			default:
				rest = append(rest, k)
			}
		}
		for _, p := range posv {
			for _, q := range negv {
				a, b := new(big.Int).Neg(coef(q.lin, best)), coef(p.lin, best)
				m := make([]*big.Int, len(l.facts))
				for j := range m {
					m[j] = new(big.Int).Add(new(big.Int).Mul(a, p.mult[j]), new(big.Int).Mul(b, q.mult[j]))
				}
				k := lcons{p.lin.scale(a).add(q.lin.scale(b)), p.strict || q.strict, m}
				if isConst(k.lin) && !contradiction(k) {
					continue
				}
				rest = append(rest, k)
			}
		}
		if len(rest) > maxLinarithFacts {
			l.fail()
		}
		set = rest
	}
}

func (l *linRun) fail() {
	var fs []string
	for _, f := range l.facts {
		op := "<="
		if f.strict {
			op = "<"
		}
		fs = append(fs, "0 "+op+" "+l.e.str(f.e))
	}
	l.e.tfail(l.st, l.pos, "linarith could not prove the goal from the facts: %s", joinFacts(fs))
}

func joinFacts(fs []string) string {
	out := ""
	for i, f := range fs {
		if i > 0 {
			out += ", "
		}
		out += f
	}
	return out
}

// proof proves False from the facts and the multipliers of k.
func (l *linRun) proof(k lcons) *kernel.Expr {
	e := l.e
	numeral := func(n *big.Int) *kernel.Expr {
		t, _ := e.classCall(l.pos, "OfNat.ofNat", l.K, natLit(n))
		return t
	}
	var sum, sumProof *kernel.Expr
	strict := false
	for i := len(l.facts) - 1; i >= 0; i-- {
		m := k.mult[i]
		if m.Sign() == 0 {
			continue
		}
		f := l.facts[i]
		term, _ := e.classCall(l.pos, "Mul.mul", nil, numeral(m), f.e)
		var p *kernel.Expr
		if f.strict {
			p = l.lemma("NumMulPos", natLit(new(big.Int).Sub(m, bigInt(1))), f.e, f.proof)
		} else {
			p = l.lemma("NumMulNonneg", natLit(m), f.e, f.proof)
		}
		if sum == nil {
			sum, sumProof, strict = term, p, f.strict
			continue
		}
		next, _ := e.classCall(l.pos, "Add.add", nil, term, sum)
		switch {
		case f.strict:
			if strict {
				sumProof = l.lemma("LeOfLt", numeral(bigInt(0)), sum, sumProof)
			}
			sumProof = l.lemma("AddPosNonneg", term, sum, p, sumProof)
		case strict:
			sumProof = l.lemma("AddNonnegPos", term, sum, p, sumProof)
		default:
			sumProof = l.lemma("AddNonneg", term, sum, p, sumProof)
		}
		sum, strict = next, strict || f.strict
	}
	c := k.lin.c
	var cK *kernel.Expr
	if c.Sign() >= 0 {
		cK = numeral(c)
	} else {
		cK, _ = e.classCall(l.pos, "Neg.neg", nil, numeral(new(big.Int).Neg(c)))
	}
	eq := e.ringProof(l.st, l.pos, e.eq(l.pos, l.K, sum, cK))
	if strict {
		h := l.lemma("PosOfEq", sum, cK, sumProof, eq)
		if c.Sign() == 0 {
			return l.lemma("LtIrrefl", cK, h)
		}
		return l.lemma("NotPosNeg", natLit(new(big.Int).Sub(new(big.Int).Neg(c), bigInt(1))), h)
	}
	h := l.lemma("NonnegOfEq", sum, cK, sumProof, eq)
	return l.lemma("NotNonnegNeg", natLit(new(big.Int).Sub(new(big.Int).Neg(c), bigInt(1))), h)
}

// numeralValue returns n if t is the numeral OfNat.ofNat(n), its
// argument a literal, or a closed natural number that computes to one.
func (e *elab) numeralValue(t *kernel.Expr) *big.Int {
	g, as := kernel.AppArgs(e.instantiate(t))
	if shortName(g) != "OfNat.ofNat" || len(as) != 3 {
		return nil
	}
	v := e.instantiate(as[2])
	if v.Kind() != kernel.KNatLit && !v.HasFVar() && !e.hasMeta(v) {
		v = e.whnf(syntax.NoPos, v)
	}
	if v.Kind() == kernel.KNatLit {
		return new(big.Int).Set(v.Nat())
	}
	return nil
}
