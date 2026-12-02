package elab

import (
	"math/big"
	"slices"

	"goproof/kernel"
)

// The search of omega: the Omega test (doc/Tactics.md §7.3). Facts are
// linear forms c + Σ cᵢ·vᵢ >= 0 over the atoms and over variables that the
// search adds; equalities are pairs of opposite facts. Each round:
//
//   - a fact with no variables and a negative constant, or a pair of
//     opposite facts whose constants add up to a negative number, refutes
//     the rest;
//   - an equality with a coefficient ±1 is solved for that variable, which
//     is substituted into the other facts;
//   - an equality with no such coefficient gets one by Pugh's modular
//     step, which adds a variable σ, defined as a linear form of the
//     others;
//   - otherwise a variable is eliminated by Fourier–Motzkin. If that is
//     not exact over the integers and the real shadow does not refute the
//     facts, the facts are split into the dark shadow and the grey ones.
//
// Each fact carries two forms: ext, over the atoms and the added
// variables, which the search uses, and real, over the atoms alone, as
// the kernel computes it from the steps. Substituting each added variable
// by its definition maps ext to real, and every step preserves that, so
// the added variables never reach the certificate: the facts that define
// them are 0 >= 0 for the kernel.

// maxOmegaFacts bounds the facts of one elimination, and maxOmegaTotal
// those of one search.
const (
	maxOmegaFacts = 2000
	maxOmegaTotal = 50000
)

// ostep is a step of a certificate, as the prelude's Step.
type ostep struct {
	kind string // "comb", "tight", or "split"
	i, j int    // fact numbers: the original facts, then those the steps add
	a, b *big.Int
	g    *big.Int
	c    *big.Int
	cs   []*big.Int
	left []ostep // of a split: the steps of the case c + cs·xs >= 0
}

// ocons is a fact of the search.
type ocons struct {
	ext, real olin
	id        int
}

// opath is the state of a path of the certificate: its steps so far, and
// the number of facts they added.
type opath struct {
	steps []ostep
	m     int
}

type osearch struct {
	o     *omegaRun
	n     int // the original facts
	nvars int // atoms and added variables
	total int // facts added, for maxOmegaTotal
}

func coef(l olin, v int) *big.Int {
	if v < len(l.cs) {
		return l.cs[v]
	}
	return bigInt(0)
}

// opposite reports whether a and b have opposite coefficients.
func opposite(a, b olin) bool {
	for i := range max(len(a.cs), len(b.cs)) {
		if new(big.Int).Add(coef(a, i), coef(b, i)).Sign() != 0 {
			return false
		}
	}
	return true
}

func (l olin) not() olin { return l.scale(bigInt(-1)).add(olin{bigInt(-1), nil}) }

func (l olin) shift(d *big.Int) olin { return olin{new(big.Int).Add(l.c, d), l.cs} }

// add records a step that adds the fact (ext, real) on the path.
func (s *osearch) add(p *opath, st ostep, ext, real olin) ocons {
	p.steps = append(p.steps, st)
	k := ocons{ext, real, s.n + p.m}
	p.m++
	s.total++
	return k
}

func (s *osearch) comb(p *opath, x, y ocons, a, b *big.Int) ocons {
	return s.add(p, ostep{kind: "comb", i: x.id, j: y.id, a: a, b: b},
		x.ext.scale(a).add(y.ext.scale(b)), x.real.scale(a).add(y.real.scale(b)))
}

// tighten divides a fact by the gcd of its coefficients, rounding its
// constant down, as the variables are integers.
func (s *osearch) tighten(p *opath, k ocons) ocons {
	g := new(big.Int)
	for _, c := range k.ext.cs {
		g.GCD(nil, nil, g, new(big.Int).Abs(c))
	}
	if g.Sign() == 0 || g.Cmp(bigInt(1)) == 0 {
		return k
	}
	div := func(cs []*big.Int) ([]*big.Int, bool) {
		out := make([]*big.Int, len(cs))
		for i, c := range cs {
			q, r := new(big.Int).QuoRem(c, g, new(big.Int))
			if r.Sign() != 0 {
				return nil, false
			}
			out[i] = q
		}
		return out, true
	}
	ecs, _ := div(k.ext.cs)
	rcs, ok := div(k.real.cs)
	if !ok {
		return k // cannot happen: the real coefficients are sums of multiples of g
	}
	rc := floorDiv(k.real.c, g)
	return s.add(p, ostep{kind: "tight", i: k.id, g: g, c: rc, cs: rcs}, olin{floorDiv(k.ext.c, g), ecs}, olin{rc, rcs})
}

// pos is the position of fact id in the kernel's list of facts on a path
// that has added m: the latest first, then the original ones.
func (s *osearch) pos(id, m int) int {
	if id < s.n {
		return m + id
	}
	return m - 1 - (id - s.n)
}

// refuted ends the path with the refuting fact k at the front.
func (s *osearch) refuted(p *opath, k ocons) []ostep {
	if s.pos(k.id, p.m) != 0 {
		s.comb(p, k, k, bigInt(1), bigInt(0))
	}
	if p.steps == nil {
		return []ostep{} // not nil, which is a failure
	}
	return p.steps
}

// search finds a certificate that refutes the facts, or nil.
func (o *omegaRun) search(facts []ofact) []ostep {
	s := &osearch{o: o, n: len(facts), nvars: len(o.atoms)}
	p := &opath{}
	var set []ocons
	for i, f := range facts {
		l := f.t.linear()
		set = append(set, s.tighten(p, ocons{l, l, i}))
	}
	return s.solve(p, set)
}

// solve refutes the facts of set on the path p, returning the steps of
// the path, or nil.
func (s *osearch) solve(p *opath, set []ocons) []ostep {
	for {
		if s.o != nil {
			s.o.e.c.poll()
		}
		if s.total > maxOmegaTotal {
			return nil
		}
		// Of facts with the same coefficients, the one with the least
		// constant implies the others.
		var rest []ocons
		strongest := map[string]int{}
		for _, k := range set {
			if isConst(k.ext) {
				if k.ext.c.Sign() < 0 {
					return s.refuted(p, k)
				}
				continue
			}
			key := csKey(k.ext)
			if i, ok := strongest[key]; ok {
				if k.ext.c.Cmp(rest[i].ext.c) < 0 {
					rest[i] = k
				}
				continue
			}
			strongest[key] = len(rest)
			rest = append(rest, k)
		}
		set = rest
		// Opposite facts: a contradiction, or an equality.
		var eqs [][2]int
		for i := range set {
			for j := i + 1; j < len(set); j++ {
				if !opposite(set[i].ext, set[j].ext) {
					continue
				}
				switch new(big.Int).Add(set[i].ext.c, set[j].ext.c).Sign() {
				case -1:
					return s.refuted(p, s.comb(p, set[i], set[j], bigInt(1), bigInt(1)))
				case 0:
					eqs = append(eqs, [2]int{i, j})
				}
			}
		}
		if len(eqs) > 0 {
			set = s.equality(p, set, eqs)
			continue
		}
		v, exact := s.choose(set)
		if v < 0 {
			return nil
		}
		if exact {
			if set = s.eliminate(p, set, v); set == nil {
				return nil
			}
			continue
		}
		// The real shadow first: it is enough for most goals.
		save := opath{slices.Clone(p.steps), p.m}
		if shadow := s.eliminate(p, set, v); shadow != nil {
			if steps := s.solve(p, shadow); steps != nil {
				return steps
			}
		}
		*p = save
		v, side := s.chooseShadow(set)
		return s.shadows(p, set, v, side)
	}
}

// choose returns the variable to eliminate, with the fewest new facts,
// one whose elimination is exact if there is one, and whether it is.
func (s *osearch) choose(set []ocons) (int, bool) {
	best, bestCost, bestExact := -1, 0, false
	for v := range s.nvars {
		np, nn := 0, 0
		lowUnit, upUnit := true, true
		for _, k := range set {
			switch c := coef(k.ext, v); c.Sign() {
			case 1:
				np++
				lowUnit = lowUnit && c.Cmp(bigInt(1)) == 0
			case -1:
				nn++
				upUnit = upUnit && c.Cmp(bigInt(-1)) == 0
			}
		}
		if np+nn == 0 {
			continue
		}
		exact := lowUnit || upUnit
		cost := np * nn
		if best < 0 || exact && !bestExact || exact == bestExact && cost < bestCost {
			best, bestCost, bestExact = v, cost, exact
		}
	}
	return best, bestExact
}

// eliminate combines each pair of facts with opposite signs of v, which
// is the real shadow, and drops the facts with v. It returns nil if there
// are too many facts.
func (s *osearch) eliminate(p *opath, set []ocons, v int) []ocons {
	var pos, neg, rest []ocons
	for _, k := range set {
		switch coef(k.ext, v).Sign() {
		case 1:
			pos = append(pos, k)
		case -1:
			neg = append(neg, k)
		default:
			rest = append(rest, k)
		}
	}
	for _, x := range pos {
		for _, y := range neg {
			a := new(big.Int).Neg(coef(y.ext, v))
			k := s.tighten(p, s.comb(p, x, y, a, coef(x.ext, v)))
			if isConst(k.ext) && k.ext.c.Sign() >= 0 {
				continue
			}
			rest = append(rest, k)
			if len(rest) > maxOmegaFacts {
				return nil
			}
		}
	}
	return rest
}

// equality solves an equality of set, given its pairs of opposite facts:
// for a variable with coefficient ±1, which is substituted into the
// other facts, or else after Pugh's modular step.
func (s *osearch) equality(p *opath, set []ocons, eqs [][2]int) []ocons {
	for _, e := range eqs {
		for v := range s.nvars {
			if new(big.Int).Abs(coef(set[e[0]].ext, v)).Cmp(bigInt(1)) == 0 {
				return s.substitute(p, set, e, v)
			}
		}
	}
	// Pugh's modular step, on the first equality: with a_k the coefficient
	// of least size, and m = |a_k| + 1, σ = -Σ q_i v_i - q_c, where
	// a = â + m·q and â, the symmetric residue modulo m, is -sign(a_k) for
	// a_k. Then e - m·(σ + Q) is an equality in which v_k has coefficient
	// -sign(a_k).
	e := eqs[0]
	plus, minus := set[e[0]], set[e[1]]
	k := -1
	for v := range s.nvars {
		if c := coef(plus.ext, v); c.Sign() != 0 && (k < 0 || new(big.Int).Abs(c).Cmp(new(big.Int).Abs(coef(plus.ext, k))) < 0) {
			k = v
		}
	}
	m := new(big.Int).Add(new(big.Int).Abs(coef(plus.ext, k)), bigInt(1))
	quot := func(a *big.Int) *big.Int {
		// q = floor((2a + m) / 2m), so that a - m·q is in [-m/2, m/2).
		t := new(big.Int).Add(new(big.Int).Lsh(a, 1), m)
		return floorDiv(t, new(big.Int).Lsh(m, 1))
	}
	sigma := s.nvars
	s.nvars++
	q := olin{quot(plus.ext.c), make([]*big.Int, sigma+1)}
	for v := range sigma {
		q.cs[v] = quot(coef(plus.ext, v))
	}
	q.cs[sigma] = bigInt(1) // σ + Q
	zero := plus.real.scale(bigInt(0))
	dplus := s.add(p, ostep{kind: "comb", i: plus.id, j: plus.id, a: bigInt(0), b: bigInt(0)}, q, zero)
	dminus := s.add(p, ostep{kind: "comb", i: plus.id, j: plus.id, a: bigInt(0), b: bigInt(0)}, q.scale(bigInt(-1)), zero)
	eplus := s.tighten(p, s.comb(p, plus, dminus, bigInt(1), m))
	eminus := s.tighten(p, s.comb(p, minus, dplus, bigInt(1), m))
	// The facts that define σ stay out of the set: solving them for σ would
	// undo the step. Solving e' for v_k turns e into an equality with
	// smaller coefficients.
	return append(slices.Clone(set), eplus, eminus)
}

// substitute eliminates v, whose coefficient in the equality e is ±1,
// from the other facts, and drops the equality.
func (s *osearch) substitute(p *opath, set []ocons, e [2]int, v int) []ocons {
	plus, minus := set[e[0]], set[e[1]]
	var out []ocons
	for i, x := range set {
		if i == e[0] || i == e[1] {
			continue
		}
		b := coef(x.ext, v)
		if b.Sign() == 0 {
			out = append(out, x)
			continue
		}
		side := plus
		if coef(plus.ext, v).Sign() == b.Sign() {
			side = minus
		}
		out = append(out, s.tighten(p, s.comb(p, x, side, bigInt(1), new(big.Int).Abs(b))))
	}
	return out
}

// greyK is the k of the grey shadows of a bound with coefficient of size
// b, against bounds on the other side with coefficients of size at most a:
// ⌊(a·b - a - b) / a⌋.
func greyK(a, b *big.Int) *big.Int {
	return floorDiv(new(big.Int).Sub(new(big.Int).Mul(a, b), new(big.Int).Add(a, b)), a)
}

// chooseShadow returns the variable and the side, 1 for lower bounds and
// -1 for upper ones, with the fewest grey shadows.
func (s *osearch) chooseShadow(set []ocons) (int, int) {
	bestV, bestSide := -1, 1
	var best *big.Int
	for v := range s.nvars {
		for _, side := range []int{1, -1} {
			amax := bigInt(0)
			n := 0
			for _, k := range set {
				c := coef(k.ext, v)
				if c.Sign() == -side && new(big.Int).Abs(c).Cmp(amax) > 0 {
					amax = new(big.Int).Abs(c)
				}
				if c.Sign() == side {
					n++
				}
			}
			if n == 0 || amax.Sign() == 0 {
				continue
			}
			cost := bigInt(0)
			for _, k := range set {
				if c := coef(k.ext, v); c.Sign() == side {
					if g := greyK(amax, new(big.Int).Abs(c)); g.Sign() >= 0 {
						cost.Add(cost, g.Add(g, bigInt(1)))
					}
				}
			}
			if best == nil || cost.Cmp(best) < 0 {
				bestV, bestSide, best = v, side, cost
			}
		}
	}
	return bestV, bestSide
}

// shadows refutes set by the dark and grey shadows of v, on the side of
// the bounds with the sign side: for each such bound L = b·v + … >= 0, or
// -b·v + … for upper bounds, in turn, with a the largest size of a
// coefficient of v on the other side and k = ⌊(a·b - a - b) / a⌋, either
// L >= k + 1, or L == i for an i from 0 to k. When every bound is so
// strengthened, the real shadow is the dark shadow, which then refutes
// the facts if they have no integer solution.
func (s *osearch) shadows(p *opath, set []ocons, v, side int) []ostep {
	amax := bigInt(0)
	var lowers []int
	for i, k := range set {
		c := coef(k.ext, v)
		if c.Sign() == -side && new(big.Int).Abs(c).Cmp(amax) > 0 {
			amax = new(big.Int).Abs(c)
		}
		if c.Sign() == side {
			lowers = append(lowers, i)
		}
	}
	var dark func(p *opath, set []ocons, j int) []ostep
	dark = func(p *opath, set []ocons, j int) []ostep {
		if j == len(lowers) {
			shadow := s.eliminate(p, set, v)
			if shadow == nil {
				return nil
			}
			return s.solve(p, shadow)
		}
		low := set[lowers[j]]
		k := greyK(amax, new(big.Int).Abs(coef(low.ext, v)))
		if k.Sign() < 0 {
			return dark(p, set, j+1)
		}
		if s.total+int(k.Int64()) > maxOmegaTotal || !k.IsInt64() {
			return nil
		}
		// L >= k + 1, or k - L >= 0 and the grey shadows.
		return s.split(p, set, low, new(big.Int).Neg(new(big.Int).Add(k, bigInt(1))),
			func(p *opath, set []ocons, strong ocons) []ostep {
				set = slices.Clone(set)
				set[lowers[j]] = strong
				return dark(p, set, j+1)
			},
			func(p *opath, set []ocons, _ ocons) []ostep {
				return s.grey(p, set, low, bigInt(0), k)
			})
	}
	return dark(p, set, 0)
}

// grey refutes set, which holds L >= i and L <= k, by the cases L == i
// and L >= i + 1.
func (s *osearch) grey(p *opath, set []ocons, low ocons, i, k *big.Int) []ostep {
	if i.Cmp(k) >= 0 {
		return s.solve(p, set)
	}
	next := new(big.Int).Add(i, bigInt(1))
	return s.split(p, set, low, new(big.Int).Neg(next),
		func(p *opath, set []ocons, _ ocons) []ostep { return s.grey(p, set, low, next, k) },
		func(p *opath, set []ocons, _ ocons) []ostep { return s.solve(p, set) })
}

// split splits on the fact low + d >= 0: the case of it is refuted by
// yes, on a new path, and the case of its negation by no, on p. Each gets
// set with its case's fact added.
func (s *osearch) split(p *opath, set []ocons, low ocons, d *big.Int, yes, no func(p *opath, set []ocons, k ocons) []ostep) []ostep {
	ext, real := low.ext.shift(d), low.real.shift(d)
	id := s.n + p.m
	left := &opath{m: p.m + 1}
	k := ocons{ext, real, id}
	s.total++
	ys := yes(left, append(slices.Clone(set), k), k)
	if ys == nil {
		return nil
	}
	p.steps = append(p.steps, ostep{kind: "split", c: real.c, cs: real.cs, left: ys})
	p.m++
	nk := ocons{ext.not(), real.not(), id}
	return no(p, append(slices.Clone(set), nk), nk)
}

// csKey is a key of the coefficients of l, without trailing zeros.
func csKey(l olin) string {
	n := len(l.cs)
	for n > 0 && l.cs[n-1].Sign() == 0 {
		n--
	}
	var b []byte
	for _, c := range l.cs[:n] {
		b = c.Append(b, 36)
		b = append(b, ',')
	}
	return string(b)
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

// proof builds CheckSound(fuel, steps, fs, xs, Eq.Refl, holds).
func (o *omegaRun) proof(facts []ofact, steps []ostep) func(xs *kernel.Expr) *kernel.Expr {
	return func(xs *kernel.Expr) *kernel.Expr {
		n := len(facts)
		var ks []*kernel.Expr
		var emit func(steps []ostep, m int)
		emit = func(steps []ostep, m int) {
			for _, s := range steps {
				// The list holds the steps' facts, latest first, then the
				// original ones.
				at := func(id int) *kernel.Expr {
					if id < n {
						return natLit(bigInt(int64(m + id)))
					}
					return natLit(bigInt(int64(m - 1 - (id - n))))
				}
				ints := func(cs []*big.Int) *kernel.Expr {
					var out []*kernel.Expr
					for _, c := range cs {
						out = append(out, intLit(c))
					}
					return listOf(intType(), out)
				}
				switch s.kind {
				case "tight":
					ks = append(ks, kernel.App(pc("Step.Tight"), at(s.i), natLit(s.g), intLit(s.c), ints(s.cs)))
				case "comb":
					ks = append(ks, kernel.App(pc("Step.Comb"), at(s.i), at(s.j), natLit(s.a), natLit(s.b)))
				case "split":
					i := len(ks)
					ks = append(ks, nil)
					emit(s.left, m+1)
					ks[i] = kernel.App(pc("Step.Split"), intLit(s.c), ints(s.cs), natLit(bigInt(int64(len(ks)-i-1))))
				}
				m++
			}
		}
		emit(steps, 0)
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
		fuel := natLit(bigInt(int64(len(ks) + 1)))
		return kernel.App(pc("CheckSound"), fuel, listOf(pc("Step"), ks), fs, xs, refl, holds)
	}
}
