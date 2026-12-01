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
