// Theorem Proving in Lean 4, chapters "The Conversion Tactic Mode" and
// "Interacting with Lean": their goals, without conv and sections.
package tactics

// Conv: rewriting at a chosen position. Goproof has no conv mode, so a
// rule given its arguments picks the subterm.

theorem ConvMulComm(a, b, c Nat) a * (b*c) == a * (c*b) {
	rewrite Nat.MulComm(b, c)
}

theorem ConvTwoSides(a, b, c Nat) (0 + a) * (b*c) == a * (c*b) {
	rewrite Nat.ZeroAdd(a), Nat.MulComm(b, c)
}

func g1(x Nat) Nat { if x > 0 { x + 1 } else { x + 2 } }

// simp does not rewrite the condition of an if, so a lemma selects the
// branch.
theorem ConvRhs(x Nat, g func(Nat) Nat, h1 g(x) == x + 1, h2 x > 0) g(x) == g1(x) {
	unfold g1
	rewrite IfPos(_, _, _, h2)
	exact h1
}

theorem IfPos[B Type, c Prop](d Decidable[c], t, e B, hc c) Ite(c, d, t, e) == t {
	cases d {
	case IsFalse(hn): contradiction
	case IsTrue(_):   rfl
	}
}

// A rule with a hypothesis: the hypothesis is given as an argument.
theorem ConvSide(x Nat, g func(Nat, Nat) Nat, h1 forall(x Nat) x != 0 -> g(x, x) == 1, h2 x != 0) g(x, x) + x == 1 + x {
	rewrite h1(x, h2)
}

// Sections: var plays the role of variable.

func Double(x Nat) Nat { x + x }

var x, y Nat

#check Double

theorem T1() Double(x + y) == Double(x) + Double(y) {
	unfold Double
	omega
}

theorem T2() Double(x * y) == Double(x) * y {
	unfold Double
	rewrite Nat.RightDistrib(x, x, y)
}

// Implicit arguments in definitions: forall[a, b A]() is Lean's ∀ {a b}.

var [A Type]

func Reflexive(r func(A, A) Prop) Prop { forall(a A) r(a, a) }

func Symmetric(r func(A, A) Prop) Prop { forall[a, b A]() r(a, b) -> r(b, a) }

func Transitive(r func(A, A) Prop) Prop { forall[a, b, c A]() r(a, b) -> r(b, c) -> r(a, c) }

func Euclidean(r func(A, A) Prop) Prop { forall[a, b, c A]() r(a, b) -> r(a, c) -> r(b, c) }

var [r func(A, A) Prop]

theorem Th1(reflr Reflexive(r), euclr Euclidean(r)) Symmetric(r) {
	intro a, b, h
	exact euclr(h, reflr(a))
}

theorem Th2(symmr Symmetric(r), euclr Euclidean(r)) Transitive(r) {
	intro a, b, c, rab, rbc
	exact euclr(symmr(rab), rbc)
}

// The book needs @euclr here, to keep the implicit arguments; Goproof
// passes a proof of Euclidean(r) as it is.
theorem Th3(reflr Reflexive(r), euclr Euclidean(r)) Transitive(r) {
	exact Th2(Th1(reflr, euclr), euclr)
}

// Attributes: @simp adds a lemma to the default simp set.

func IsPrefix(l1, l2 List[A]) Prop { exists(t List[A]) l1.Append(t) == l2 }

@simp
theorem IsPrefixSelf(as List[A]) IsPrefix(as, as) {
	exact {List.Nil, as.AppendNil()}
}

theorem IsPrefix123() IsPrefix(List[Nat]{1, 2, 3}, {1, 2, 3}) {
	simp
}
