package examples

// One example of every tactic and combinator of the spec (§7).

import . "std/classical"

var [P, Q, R Prop]

// intro, apply, exact
theorem ApplyDemo(hpq P -> Q, hqr Q -> R) P -> R {
	intro hp
	apply hqr
	apply hpq
	exact hp
}

// intro with a pattern; constructor; focus blocks
theorem ConstructorDemo() P && Q -> Q && P {
	intro {hp, hq}
	constructor
	{ exact hq }
	{ exact hp }
}

// left, right, assumption; try with an alternative
theorem TryDemo(hp P) Q || P {
	try { left; assumption } else { right; assumption }
}

// exists: supplies the witness, then closes add(2, 2) == 4 by rfl
theorem ExistsDemo() exists(n Nat) add(n, n) == 4 {
	exists 2
}

// rewrite left to right, and right to left at a hypothesis
theorem RewriteDemo(a, b, c Nat, h1 a == b, h2 add(b, c) == 0) add(a, c) == 0 {
	rewrite h1
	exact h2
}

theorem RewriteAtDemo(a, b, c Nat, h1 a == b, h2 add(b, c) == 0) add(a, c) == 0 {
	rewrite <-h1 at h2
	exact h2
}

// unfold, show, rfl
theorem UnfoldDemo(n Nat) add(n, Succ(Zero)) == Succ(n) {
	unfold add
	show Nat.Succ(add(n, Zero)) == Nat.Succ(n)
	rfl
}

// contradiction, exfalso
theorem ContradictionDemo(n Nat, h Nat.Succ(n) == Zero) P {
	contradiction
}

theorem ExfalsoDemo(hp P, hnp !P) Q {
	exfalso
	exact hnp(hp)
}

// induction with generalizing: the induction hypothesis must hold for
// every accumulator m.
func addAcc(m, n Nat) Nat {
	switch n {
	case Zero:    m
	case Succ(k): addAcc(Succ(m), k)
	}
}

theorem AddAccEq(m, n Nat) addAcc(m, n) == add(m, n) {
	induction n generalizing m {
	case Zero:
		rfl
	case Succ(k, ih):
		show addAcc(Succ(m), k) == Succ(add(m, k))
		rewrite ih(Succ(m))
		exact SuccAdd(m, k)
	}
}

// revert
theorem RevertDemo(n Nat, h n == 0) add(n, 0) == 0 {
	revert h
	intro h'
	rewrite h'
}

// clear, rename
theorem ClearDemo(hp P, hq Q) P {
	clear hq
	rename hp as h
	exact h
}

// specialize: a hypothesis replaced by an application of it
theorem SpecializeDemo(p func(Nat) Prop, h forall(n Nat) p(n)) p(3) {
	specialize h(3)
	exact h
}

// generalize: a term of the target becomes a variable
theorem GeneralizeDemo(p func(Nat) Prop, h forall(n Nat) p(n), a Nat) p(add(a, a)) {
	generalize add(a, a) == m
	exact h(m)
}

// subst: a variable replaced by its value
theorem SubstDemo(a, b Nat, h a == add(b, 1), hb b == 2) a == 3 {
	subst h
	subst hb
	rfl
}

// injection: equal constructor applications have equal fields
theorem InjectionDemo(m, n Nat, h Nat.Succ(m) == Nat.Succ(n)) n == m {
	injection h as hmn
	exact hmn.Symm()
}

// funext: functions that agree everywhere (by Funext, which depends on
// Quot.Sound)
theorem FunextDemo() (func(n Nat) { add(n, 0) }) == (func(n Nat) { n }) {
	funext n
	rfl
}

// induction using an eliminator of one's own: strong induction
theorem StrongRec[motive func(n Nat) Prop](step forall(n Nat) (forall(m Nat) m < n -> motive(m)) -> motive(n), n Nat) motive(n) {
	exact WellFounded.Fix[C: motive](NatLtWf(), step, n)
}

theorem InductionUsingDemo(n Nat) n == 0 || n >= 1 {
	induction n using StrongRec {
	case step(n, ih): omega
	}
}

// calc
theorem CalcDemo(a, b Nat, h a == b) add(a, 0) == add(0, b) {
	calc {
		add(a, 0) == a : AddZero(a)
		_ == b         : h
		_ == add(0, b) : ZeroAdd(b).Symm()
	}
}

// Local definitions: a hypothesis, and one proved by a nested tactic block
theorem LocalDemo(hpq P -> Q, hp P) Q && P {
	hq := hpq(hp)
	var both Q && P = proof {
		constructor
		{ exact hq }
		{ exact hp }
	}
	exact both
}

// for: repeat until the block fails (here, when no goals are left)
theorem ForDemo(hp P, hq Q, hr R) P && Q && R {
	for { try { constructor } else { assumption } }
}

// all, and a case block with default
theorem AllDemo(b Bool) negb(negb(negb(b))) == negb(b) {
	cases b
	all { rfl }
}

theorem DefaultDemo(b Bool) and(b, true) == b {
	cases b {
	case true: rfl
	default:   rfl
	}
}

// simp at every hypothesis and the target
theorem SimpAtAllDemo(a, b Nat, h add(Zero, a) == b) add(Zero, b) == add(Zero, a) {
	simp only ZeroAdd at *
	exact h.Symm()
}

// simp only, at a hypothesis
theorem SimpAtDemo(n Nat, h add(Zero, n) == 5) n == 5 {
	simp only ZeroAdd at h
	exact h
}

// simp *: the hypotheses are rules too
theorem SimpStarDemo(a, b, c Nat, h1 a == b, h2 b == c) a + 0 == c { simp * }

// simp collects like terms, and cancels them in comparisons
theorem SimpLinearDemo(x, y Nat, h x < y) x + 1 + 1 < 2 + y {
	simp
	exact h
}

// ring: equations of commutative rings
theorem RingDemo(a, b Int) (a - b)*(a+b) == a^2 - b^2 { ring }

// decide
theorem DecideDemo() 10 % 3 == 1 {
	decide
}

// omega
theorem OmegaDemo(a, b Nat, h a < b) a + 1 <= b {
	omega
}

// A dot import: Em is classical.Em.
theorem EmDemo() P || !P {
	exact Em(P)
}

// sorry: accepted with a warning, and reported by #axioms.
theorem SorryDemo(n Nat) add(n, n) == mul(2, n) {
	sorry
}

#axioms SorryDemo // SorryAx
