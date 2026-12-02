// Theorem Proving in Lean 4, "Inductive Types": tactics for inductive
// types, inductive families, and mutual and nested types.
package indtypes

import "std/classical"

// Tactics for inductive types.

theorem CasesNat(p func(Nat) Prop, hz p(0), hs forall(n Nat) p(Nat.Succ(n))) forall(n Nat) p(n) {
	intro n
	cases n
	exact hz
	apply hs
}

theorem SuccPred(n Nat, h n != 0) Nat.Succ(Nat.Pred(n)) == n {
	cases n {
	case Zero:    exact Absurd(Eq.Refl, h)
	case Succ(m): rfl
	}
}

theorem Absurd[a, b Prop](ha a, hna !a) b {
	exact switch hna(ha) {}
}

// cases defines data too.
func F(n Nat) Nat {
	switch n {
	case Zero:    3
	case Succ(_): 7
	}
}

theorem F0() F(0) == 3 { rfl }
theorem F5() F(5) == 7 { rfl }

type Foo inductive {
	Bar1(a, b Nat)
	Bar2(c, d, e Nat)
}

// Clauses may come in any order.
func Silly(x Foo) Nat {
	switch x {
	case Bar2(_, _, e): e
	case Bar1(_, b):    b
	}
}

// cases on a term generalizes it first.
theorem CasesTerm(p func(Nat) Prop, hz p(0), hs forall(n Nat) p(Nat.Succ(n)), m, k Nat) p(m + 3*k) {
	cases m + 3*k
	exact hz
	apply hs
}

// The same with generalize, then cases on the new variable.
theorem GeneralizeTerm(p func(Nat) Prop, hz p(0), hs forall(n Nat) p(Nat.Succ(n)), m, k Nat) p(m + 3*k) {
	generalize m + 3*k == n
	cases n
	exact hz
	apply hs
}

theorem CasesOr(p Prop, m, n Nat, h1 m < n -> p, h2 m >= n -> p) p {
	cases m.LtOrGe(n) {
	case Inl(hlt): exact h1(hlt)
	case Inr(hge): exact h2(hge)
	}
}

theorem SubOrNe(m, n Nat) m - n == 0 || m != n {
	cases classical.Em(m == n) {
	case Inl(heq): rewrite heq; left; omega
	case Inr(hne): right; exact hne
	}
}

theorem ZeroAddInd(n Nat) 0 + n == n {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): rewrite Nat.AddSucc, ih
	}
}

// Destructuring in intro.
theorem IntroPattern(p, q, r, s Prop) s && q && r -> p && r -> q && p {
	intro {_, hq, _}, {hp, _}
	exact {hq, hp}
}

theorem Injection(m, n, k Nat, h Nat.Succ(Nat.Succ(m)) == Nat.Succ(Nat.Succ(n))) n + k == m + k {
	injection h as h1
	injection h1 as h2
	rewrite h2
}

theorem SuccNeZero(m, n Nat, h Nat.Succ(m) == 0) n == n + 7 {
	contradiction
}

theorem SevenNeFour(h 7 == 4) False {
	contradiction
}

// Inductive families.

type Vect[A Type] inductive(n Nat) {
	Nil                     : Vect[A](0)
	Cons(a A, v Vect[A](n)) : Vect[A](n + 1)
}

// Mutual and nested inductive types.

type Even inductive(n Nat) Prop {
	Zero           : Even(0)
	Succ(h Odd(n)) : Even(n + 1)
}

type Odd inductive(n Nat) Prop {
	Succ(h Even(n)) : Odd(n + 1)
}

type Tree[A Type] inductive {
	Node(a A, ts TreeList[A])
}

type TreeList[A Type] inductive {
	Nil
	Cons(t Tree[A], ts TreeList[A])
}

// A nested type: the elaborator turns List[NTree[A]] into a mutual group.
type NTree[A Type] inductive {
	Mk(a A, ts List[NTree[A]])
}

func (t NTree[A]) Size() Nat {
	switch t {
	case Mk(_, ts): ts.Size() + 1
	}
}

func (ts NTree.List[A]) Size() Nat {
	switch ts {
	case Nil:        0
	case Cons(t, r): t.Size() + r.Size()
	}
}

#eval NTree.Mk(1, {NTree.Mk(2, {}), NTree.Mk(3, {})}).Size() // 3

// Equality, as a user type. Subst is its recursor, or a switch.

type MyEq[A Type, a A] inductive(b A) Prop {
	Refl : MyEq[A, a](a)
}

var [A, B Type, a, b, c A]

theorem SubstRec[p func(A) Prop](h1 MyEq[A, a](b), h2 p(a)) p(b) {
	exact MyEq.Rec[motive: func(x A, _ MyEq[A, a](x)) { p(x) }](h2, h1)
}

theorem Subst[p func(A) Prop](h1 MyEq[A, a](b), h2 p(a)) p(b) {
	exact switch h1 {
	case Refl: h2
	}
}

theorem Symm(h MyEq[A, a](b)) MyEq[A, b](a) {
	exact switch h {
	case Refl: MyEq.Refl
	}
}

theorem Trans(h1 MyEq[A, a](b), h2 MyEq[A, b](c)) MyEq[A, a](c) {
	exact switch h2 {
	case Refl: h1
	}
}

theorem Congr(f func(A) B, h MyEq[A, a](b)) MyEq[B, f(a)](f(b)) {
	exact switch h {
	case Refl: MyEq.Refl
	}
}
