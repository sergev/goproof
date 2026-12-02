// Theorem Proving in Lean 4, chapter "Tactics".
package tactics

import "std/list"

var [p, q, r Prop]

// Entering tactic mode.

theorem Test(hp p, hq q) p && q && p {
	apply And.Mk
	exact hp
	apply And.Mk
	exact hq
	exact hp
}

theorem TestTerms(hp p, hq q) p && q && p {
	apply And.Mk(hp)
	exact And.Mk(hq, hp)
}

// Focus blocks name no case, but show the structure.
theorem TestFocus(hp p, hq q) p && q && p {
	constructor
	{ exact hp }
	{
		constructor
		{ exact hq }
		{ exact hp }
	}
}

// Basic tactics.

theorem Distrib() p && (q || r) <-> (p && q) || (p && r) {
	constructor
	{
		intro h
		cases h.right {
		case Inl(hq): left; exact {h.left, hq}
		case Inr(hr): right; exact {h.left, hr}
		}
	}
	{
		intro h
		cases h {
		case Inl(hpq): exact {hpq.left, Or.Inl(hpq.right)}
		case Inr(hpr): exact {hpr.left, Or.Inr(hpr.right)}
		}
	}
}

// Tactics build data too.
func IdTac[A Type]() A -> A {
	proof {
		intro a
		exact a
	}
}

theorem ReflTac[A Type]() forall(x A) x == x {
	intro x
	exact Eq.Refl
}

theorem IntroSeveral() forall(a, b, c Nat) a == b -> a == c -> c == b {
	intro a, b, c, h1, h2
	exact h2.Symm().Trans(h1)
}

theorem IntroPattern[A Type](P, Q func(A) Prop) (exists(x A) P(x) && Q(x)) -> exists(x A) Q(x) && P(x) {
	intro {w, hpw, hqw}
	exact {w, hqw, hpw}
}

theorem IntroCases[A Type](P, Q func(A) Prop) (exists(x A) P(x) || Q(x)) -> exists(x A) Q(x) || P(x) {
	intro {w, h}
	cases h {
	case Inl(h): exact {w, Or.Inr(h)}
	case Inr(h): exact {w, Or.Inl(h)}
	}
}

theorem ApplyTrans(x, y, z, w Nat, h1 x == y, h2 y == z, h3 z == w) x == w {
	apply h1.Trans
	apply h2.Trans
	assumption
}

theorem RflBeta(y Nat) (func(x Nat) { 0 })(y) == 0 {
	rfl
}

theorem RepeatAssumption(x, y, z, w Nat, h1 x == y, h2 y == z, h3 z == w) x == w {
	rewrite h1, h2
	assumption
}

theorem RevertIntro(x Nat) x == x {
	revert x
	intro y
	rfl
}

theorem RevertHyp(x, y Nat, h x == y) y == x {
	revert h
	intro h1
	rewrite h1
}

// More tactics.

theorem OrSwapCases() p || q -> q || p {
	intro h
	cases h {
	case Inl(hp): right; exact hp
	case Inr(hq): left; exact hq
	}
}

// Without a case block, the goals stay, in order; all runs on each.
theorem OrSelf() p || p -> p {
	intro h
	cases h
	all { assumption }
}

theorem AndSwapCases() p && q -> q && p {
	intro h
	cases h {
	case Mk(hp, hq): constructor; exact hq; exact hp
	}
}

theorem ExistsOr(P, Q func(Nat) Prop) (exists(x Nat) P(x)) -> exists(x Nat) P(x) || Q(x) {
	intro h
	cases h {
	case Intro(x, px): exists x; left; exact px
	}
}

func SwapPair[A, B Type](pr Prod[A, B]) Prod[B, A] {
	switch pr {
	case {a, b}: {b, a}
	}
}

theorem NatCases(P func(Nat) Prop, h0 P(0), h1 forall(n Nat) P(Nat.Succ(n)), m Nat) P(m) {
	cases m {
	case Zero:     exact h0
	case Succ(m1): exact h1(m1)
	}
}

theorem ContradictionTac() p && !p -> q {
	intro {hp, hnp}
	contradiction
}

// Structuring tactic proofs: show and local definitions.

theorem Structured() p && (q || r) -> (p && q) || (p && r) {
	intro {hp, hqr}
	show (p && q) || (p && r)
	cases hqr {
	case Inl(hq):
		hpq := And{hp, hq}
		left
		exact hpq
	case Inr(hr):
		hpr := And{hp, hr}
		right
		exact hpr
	}
}

theorem ShowDefeq(n Nat) n + 1 == Nat.Succ(n) {
	show Nat.Succ(n) == Nat.Succ(n)
	rfl
}

theorem LetTac() exists(x Nat) x + 2 == 8 {
	a := 3 * 2
	exists a
}

// Tactic combinators.

theorem OrLeftOrRight(hp p) p || q {
	try { left; assumption } else { right; assumption }
}

theorem OrRightOrLeft(hq q) p || q {
	try { left; assumption } else { right; assumption }
}

// repeat is for.
theorem RepeatFirst(hr r) p || q || r {
	for { try { left; assumption } else try { right; assumption } else { right } }
}

theorem AllGoals(hp p, hq q, hr r) p && q && r {
	constructor
	all { try { constructor } }
	all { assumption }
}

theorem DeepAnd(hp p, hq q, hr r) p && ((p && q) && r) && (q && r && p) {
	for { all { try { constructor } else { assumption } } }
}

// Rewriting.

theorem RwChain(k Nat, f func(Nat) Nat, h1 f(0) == 0, h2 k == 0) f(k) == 0 {
	rewrite h2, h1
}

theorem RwHyp(x, y Nat, P func(Nat) Prop, h q -> x == y, h1 P(y), hq q) P(x) {
	rewrite h(hq)
	assumption
}

theorem RwBack(a, b Nat, f func(Nat) Nat, h1 a == b, h2 f(a) == 0) f(b) == 0 {
	rewrite <-h1, h2
}

theorem RwComm(a, b, c Nat) a + b + c == a + c + b {
	rewrite Nat.AddAssoc, Nat.AddComm(b), <-Nat.AddAssoc
}

theorem RwAt(f func(Nat) Nat, a Nat, h a + 0 == 0) f(a) == f(0) {
	rewrite Nat.AddZero at h
	rewrite h
}

// Using the simplifier.

theorem SimpArith(x, y, z Nat) (x + 0) * (0+y*1+z*0) == x * y {
	simp
}

theorem SimpThenAssumption(x, y, z Nat, P func(Nat) Prop, h P(x * y)) P((x + 0) * (0 + y*1 + z*0)) {
	simp
	assumption
}

theorem SimpAt(x, y, z Nat, P func(Nat) Prop, h P((x + 0) * (0 + y*1 + z*0))) P(x * y) {
	simp at h
	assumption
}

theorem SimpAtAll(x, x', y, y' Nat, h1 x + 0 == x', h2 y + 0 == y') x + y + 0 == x' + y' {
	simp at *
	simp h1, h2
}

theorem SimpReverse(xs List[Nat]) xs.Append({1, 2, 3}).Reverse() == List[Nat]{3, 2, 1}.Append(xs.Reverse()) {
	simp List.ReverseAppend
}

theorem SimpLengthReverse[A Type](xs, ys List[A]) xs.Append(ys).Reverse().Length() == xs.Length() + ys.Length() {
	simp only List.LengthReverse, List.LengthAppend
}

func f(m, n Nat) Nat { m + n + m }

theorem SimpDef(m, n Nat, h n == 1, h1 0 == m) f(m, n) == n {
	simp h, h1.Symm(), f
}

theorem SimpHyps(f func(Nat) Nat, k Nat, h1 f(0) == 0, h2 k == 0) f(k) == 0 {
	simp h1, h2
}

theorem SimpComm(u, w, x, y, z Nat, h1 x == y + z, h2 w == u + x) w == z + y + u {
	rewrite h2, h1
	omega
}

theorem SimpProp(hp p) p && q <-> q {
	simp hp
}

theorem SimpOr(hp p, hq q) p && (q || r) {
	simp hp, hq
}

var [A Type]

func MkSymm(xs List[A]) List[A] { xs.Append(xs.Reverse()) }

theorem ReverseMkSymm(xs List[A]) MkSymm(xs).Reverse() == MkSymm(xs) {
	simp MkSymm, List.ReverseAppend, List.ReverseReverse
}

theorem AppendMkSymm(xs, ys List[Nat]) xs.Append(MkSymm(ys)).Reverse() == MkSymm(ys).Append(xs.Reverse()) {
	simp List.ReverseAppend, ReverseMkSymm
}

theorem AppendMkSymmAt(xs, ys List[Nat], P func(List[Nat]) Prop, h P(xs.Append(MkSymm(ys)).Reverse())) P(MkSymm(ys).Append(xs.Reverse())) {
	simp List.ReverseAppend, ReverseMkSymm at h
	assumption
}

// The goals of simp +arith, by omega.
theorem Arith(x, y Nat) 0 < 1 + x && x + y + 2 >= y + 1 {
	constructor
	all { omega }
}

// Exercise 2: one line, with combinators.
theorem OneLine(hp p) (p || q || r) && (q || p || r) && (q || r || p) {
	for { all { try { assumption } else try { left; assumption } else try { right; left; assumption } else try { right; right; assumption } else { constructor } } }
}
