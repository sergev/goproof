package p

// Tactic blocks (§7).

var [P, Q Prop]

// exact, with proof blocks nested in its term.
theorem Both(hp P, hq Q) P && Q {
	exact And.Mk(proof { exact hp }, proof { exact hq })
}

theorem Nested(hp P) P {
	exact proof {
		exact proof { exact hp }
	}
}

// A proof block as an ordinary term.
func witness(n Nat) Nat { n }

theorem Refl3() witness(3) == 3 { exact proof { exact Eq.Refl } }

// A decreasing clause proved by a tactic block.
func toZero(n Nat) Nat decreasing n proof { exact Eq.Refl } {
	switch n {
	case Zero:    0
	case Succ(k): toZero(0) + 1
	}
}

#check Both
#eval toZero(5)

var [R Prop]

// intro, apply, exact (§7.4).
theorem ApplyDemo(hpq P -> Q, hqr Q -> R) P -> R {
	intro hp
	apply hqr
	apply hpq
	exact hp
}

// intro with a pattern.
theorem Swap() P && Q -> Q && P {
	intro {hp, hq}
	exact And.Mk(hq, hp)
}

theorem ExistsSwap() (exists(n Nat) n == 2) -> exists(m Nat) 2 == m {
	intro {n, h}
	exact Exists.Intro(n, h.Symm())
}

// intro with no names, and with _.
theorem IntroAll() P -> Q -> P {
	intro
	assumption
}

theorem IntroWild(hp P) Q -> P {
	intro _
	exact hp
}

// !P unfolds to P -> False.
theorem NotNot(hp P) !!P {
	intro hn
	exact hn(hp)
}

// apply leaves the arguments it cannot infer as goals.
theorem ApplyGoals(hp P, hq Q) P && Q {
	apply And.Mk
	exact hp
	exact hq
}

// Holes in the term follow, in order.
theorem ApplyHoles(hp P, hq Q, hr R) (P && Q) && R {
	apply And.Mk(And.Mk(_, hq), _)
	exact hp
	exact hr
}

// if splits on a decidable condition (§7.5); else if chains splits.
theorem IfSplit(a, b Nat) (if a <= b { b } else { a }) >= a {
	if h := a <= b {
		simp h
	} else {
		simp h
		omega
	}
}

theorem IfChain(a Nat) a < 2 || a == 2 || a > 2 {
	if h := a < 2 {
		left; exact h
	} else if e := a == 2 {
		right; left; exact e
	} else {
		right; right; omega
	}
}

theorem IfAnonymous(a Nat) a == a { if a == 0 { rfl } else { rfl } }

// exfalso, assumption
theorem Exfalso(h False) P {
	exfalso
	assumption
}

// show, rfl
func double(n Nat) Nat { n + n }

theorem ShowRfl(n Nat) double(n) == n + n {
	show n + n == n + n
	rfl
}

theorem RflIff() P <-> P { rfl }

// revert, with the hypotheses that depend on the reverted name.
theorem Revert(n Nat, h n == 0) n == 0 {
	revert n
	intro m, hm
	exact hm
}

// Local definitions (§7.3): a hypothesis, a let, one proved by a nested
// tactic block, and destructuring.
theorem LocalDemo(hpq P -> Q, hp P) Q && P {
	hq := hpq(hp)
	var both Q && P = proof {
		apply And.Mk
		exact hq
		exact hp
	}
	exact both
}

theorem LetDemo() double(2) == 4 {
	n := 2
	show double(n) == 4
	rfl
}

theorem Destructure(h exists(n Nat) n + 1 == 3) exists(m Nat) 3 == m + 1 {
	n, hn := h
	exact Exists.Intro(n, hn.Symm())
}

theorem DestructurePair(h P && Q && R) R {
	_, _, hr := h
	exact hr
}

// constructor, left, right (§7.4).
theorem ConstructorDemo(hp P, hq Q) Q && P {
	constructor
	exact hq
	exact hp
}

theorem IffDemo() P && Q <-> Q && P {
	constructor
	intro {hp, hq}
	exact And.Mk(hq, hp)
	intro {hq, hp}
	exact And.Mk(hp, hq)
}

theorem LeftDemo(hp P) P || Q {
	left
	exact hp
}

theorem RightDemo(hq Q) P || Q {
	right
	assumption
}

theorem TrueDemo() True { constructor }

// exists supplies the witness, then closes 2 + 2 == 4 by rfl.
theorem ExistsDemo() exists(n Nat) n + n == 4 {
	exists 2
}

theorem ExistsTwo() exists(n Nat) exists(m Nat) n + m == 5 {
	exists 2, 3
}

theorem ExistsOpen(hp P) exists(n Nat) P {
	exists 0
	exact hp
}

// contradiction (§7.4).
func isOdd(n Nat) Bool {
	switch n {
	case 0:     false
	case 1:     true
	case k + 2: isOdd(k)
	}
}

theorem FromFalse(h False) P { contradiction }

theorem FromNot(hp P, hn !P) Q { contradiction }

theorem FromNe(n Nat, h n != n) Q { contradiction }

theorem FromCtors(n Nat, h Nat.Succ(n) == Nat.Zero) P { contradiction }

theorem FromNumerals(h 3 == 0) P { contradiction }

theorem FromUnfolding(h isOdd(0) == true) P { contradiction }

// rewrite (§7.4), left to right, right to left, at a hypothesis, and with
// a lemma whose parameters the first match fills in.
func add(m, n Nat) Nat {
	switch n {
	case Zero:    m
	case Succ(k): Nat.Succ(add(m, k))
	}
}

theorem RewriteDemo(a, b, c Nat, h1 a == b, h2 add(b, c) == 0) add(a, c) == 0 {
	rewrite h1
	exact h2
}

theorem RewriteAtDemo(a, b, c Nat, h1 a == b, h2 add(b, c) == 0) add(a, c) == 0 {
	rewrite <-h1 at h2
	exact h2
}

theorem AddZero(n Nat) add(n, 0) == n { exact add.Eq1 }

theorem RewriteLemma(a, b Nat) add(add(a, 0), b) == add(a, b) {
	rewrite AddZero
}

theorem RewriteTwo(a, b, c Nat, h1 a == b, h2 b == c) a == c {
	rewrite h1, h2
}

theorem RewriteAll(a, b Nat, h a == b) add(a, a) == add(b, b) {
	rewrite h
}

// unfold (§7.4): a definition by δ, and a recursive function by one step,
// where its arguments select a case.
theorem UnfoldDemo(n Nat) add(n, Nat.Succ(Nat.Zero)) == Nat.Succ(n) {
	unfold add
	show Nat.Succ(add(n, 0)) == Nat.Succ(n)
	unfold add
	show Nat.Succ(n) == Nat.Succ(n)
	rfl
}

theorem UnfoldStuck(n, k Nat, h add(Nat.Succ(k), n) == 0) add(Nat.Succ(k), n) == 0 {
	unfold add
	exact h
}

theorem UnfoldDouble(n Nat) double(n) == n + n {
	unfold double
	show n + n == n + n
	rfl
}

theorem UnfoldAt(n Nat, h double(n) == 4) n + n == 4 {
	unfold double at h
	exact h
}

func (xs List[Nat]) app(ys List[Nat]) List[Nat] {
	switch xs {
	case Nil:        ys
	case Cons(x, r): Cons(x, r.app(ys))
	}
}

theorem UnfoldCons(x Nat, r List[Nat]) List.Cons(x, r).app(List.Nil) == List.Cons(x, r.app(List.Nil)) {
	unfold List.app
	show List.Cons(x, r.app(List.Nil)) == List.Cons(x, r.app(List.Nil))
	rfl
}

// cases (§7.5), with and without a case block.
theorem CasesOr(h P || Q) Q || P {
	cases h {
	case Inl(hp): right; exact hp
	case Inr(hq): left; exact hq
	}
}

theorem CasesOrGoals(h P || Q) Q || P {
	cases h
	right
	assumption
	left
	assumption
}

theorem CasesExists(h exists(n Nat) n + 1 == 3) exists(m Nat) 3 == m + 1 {
	cases h {
	case Intro(n, hn): exact Exists.Intro(n, hn.Symm())
	}
}

func negb(b Bool) Bool {
	switch b {
	case true:  false
	case false: true
	}
}

theorem CasesBool(b Bool) negb(negb(b)) == b {
	cases b {
	case true:  rfl
	case false: rfl
	}
}

theorem DefaultDemo(b Bool) and(b, true) == b {
	cases b {
	case true: rfl
	default:   rfl
	}
}

theorem CasesNat(n Nat) n == 0 || exists(k Nat) n == k+1 {
	cases n {
	case Zero:    left; rfl
	case Succ(k): right; exists k
	}
}

// A family: the impossible constructor is left out.
type Even inductive(n Nat) Prop {
	Zero            : Even(0)
	Step(h Even(n)) : Even(n + 2)
}

var [n Nat]

theorem EvenPred(h Even(n + 2)) Even(n) {
	cases h {
	case Step(h'): exact h'
	}
}

theorem NotEvenOne(h Even(1)) False {
	cases h
}

// A variable index is generalized.
theorem EvenCases(h Even(n)) n == 0 || exists(m Nat) n == m+2 {
	cases h {
	case Zero:    left; rfl
	case Step(_): right; exact Exists.Intro(_, Eq.Refl)
	}
}

// A term that is not a variable.
theorem CasesTerm(b Bool) negb(b) == true || negb(b) == false {
	cases negb(b)
	right
	rfl
	left
	rfl
}

// Nested patterns of intro.
theorem NestedIntro() P && (Q && R) -> R {
	intro {hp, {hq, hr}}
	exact hr
}

// induction (§7.5).
theorem ZeroAdd(a Nat) add(0, a) == a {
	induction a {
	case Zero: rfl
	case Succ(k, ih):
		unfold add
		rewrite ih
	}
}

theorem ZeroAddGoals(a Nat) add(0, a) == a {
	induction a
	rfl
	unfold add
	rewrite ih
}

// generalizing: the induction hypothesis holds for every accumulator.
func addAcc(m, a Nat) Nat {
	switch a {
	case Zero:    m
	case Succ(k): addAcc(Nat.Succ(m), k)
	}
}

theorem SuccAdd(m, a Nat) add(Nat.Succ(m), a) == Nat.Succ(add(m, a)) {
	induction a {
	case Zero: rfl
	case Succ(k, ih):
		unfold add
		rewrite ih
	}
}

theorem AddAccEq(m, a Nat) addAcc(m, a) == add(m, a) {
	induction a generalizing m {
	case Zero:
		rfl
	case Succ(k, ih):
		show addAcc(Nat.Succ(m), k) == Nat.Succ(add(m, k))
		rewrite ih(Nat.Succ(m))
		exact SuccAdd(m, k)
	}
}

// Induction on lists, and on a proof of an inductive predicate.
theorem AppNil(xs List[Nat]) xs.app(List.Nil) == xs {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.app
		rewrite ih
	}
}

func isEven(q Nat) Bool {
	switch q {
	case 0:     true
	case 1:     false
	case k + 2: isEven(k)
	}
}

theorem EvenIsEven(h Even(n)) isEven(n) == true {
	induction h {
	case Zero:         rfl
	case Step(h', ih): exact ih
	}
}

// A hypothesis that depends on the variable is generalized.
theorem DepHyp(a Nat, h a == a) a == a {
	induction a
	exact h
	exact h
}

// calc (§7.6): == chains, == with another relation, and <= with < on Nat.
theorem AddZeroR(a Nat) add(a, 0) == a { exact add.Eq1 }

theorem CalcDemo(a, b Nat, h a == b) add(a, 0) == add(0, b) {
	calc {
		add(a, 0) == a : AddZeroR(a)
		_ == b         : h
		_ == add(0, b) : ZeroAdd(b).Symm()
	}
}

theorem CalcLe(a, b, c Nat, h1 a <= b, h2 b < c, h3 c == 7) a < 7 {
	calc {
		a <= b : h1
		_ < c  : h2
		_ == 7 : h3
	}
}

theorem CalcLt(a, b, c Nat, h1 a < b, h2 b < c) a < c {
	calc {
		a < b : h1
		_ < c : h2
	}
}

theorem CalcLtLe(a, b, c, d Nat, h1 a < b, h2 b <= c, h3 d == a) d < c {
	calc {
		d == a : h3
		_ < b  : h1
		_ <= c : h2
	}
}

// Combinators (§7.7): focus blocks, try with alternatives, for, and all.
theorem FocusDemo() P && Q -> Q && P {
	intro {hp, hq}
	constructor
	{ exact hq }
	{ exact hp }
}

theorem TryDemo(hp P) Q || P {
	try { left; assumption } else { right; assumption }
}

theorem TryChain(hp P) Q || (R || P) {
	try { left; assumption } else try { right; left; assumption } else { right; right; assumption }
}

theorem TryAlone(hp P) P {
	try { exfalso; assumption }
	exact hp
}

theorem ForDemo(hp P, hq Q, hr R) P && Q && R {
	for { try { constructor } else { assumption } }
}

theorem AllDemo(b Bool) negb(negb(negb(b))) == negb(b) {
	cases b
	all { rfl }
}

// More of examples/tactics.gp.
theorem ExfalsoDemo(hp P, hnp !P) Q {
	exfalso
	exact hnp(hp)
}

theorem RevertDemo(a Nat, h a == 0) add(a, 0) == 0 {
	revert h
	intro h'
	rewrite h'
}

theorem ContradictionDemo(a Nat, h Nat.Succ(a) == Nat.Zero) P {
	contradiction
}

// The helpers of division and remainder are visible (§5.7).
#eval Nat.DivAux(8, 7, 2)
#eval Nat.ModAux(8, 7, 2)

// decide evaluates the decision of the target (§7.8).
theorem decideNat() 2 + 2 == 4 && 10%3 == 1 { decide }

theorem decideInt() Int.NegSucc(2) < 0 && !(Int.OfNat(3) == Int.OfNat(4)) { decide }

theorem decideBool() and(true, not(false)) == true { decide }
