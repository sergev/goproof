package p

// Functions, theorems, axioms, and aliases, explicit as M4 needs.

func double(n Nat) Nat { Nat.Add(n, n) }

func four() Nat { double(double(Nat.Succ(Nat.Zero))) }

func id[u Level, A Sort(u)](x A) A { x }

func idNat(n Nat) Nat { id[Nat](n) }

func compose[A, B, C Type](g func(B) C, f func(A) B) func(A) C {
	func(x A) { g(f(x)) }
}

func twice(f func(Nat) Nat) Nat -> Nat { compose[Nat, Nat, Nat](f, f) }

theorem DoubleZero() Eq[Nat](double(Nat.Zero), Nat.Zero) {
	exact Eq.Refl[Nat, Nat.Zero]
}

theorem FourIsFour() Eq[Nat](four(), double(double(Nat.Succ(Nat.Zero)))) {
	exact Eq.Refl[Nat, four]
}

theorem Refl[A Type](x A) Eq[A](x, x) { exact Eq.Refl[A, x] }

axiom Choice[u Level](A Sort(u)) A

axiom P(n Nat) Prop

type Pred[A Type] = func(A) Prop

type Rel[A Type] = func(A, A) Prop

func always[A Type]() Pred[A] { func(x A) { True } }

func eqRel[A Type]() Rel[A] { func(x, y A) { Eq[A](x, y) } }

theorem Always(n Nat) always[Nat](n) { exact True.Intro }

theorem EqRel(n Nat) eqRel[Nat](n, n) { exact Refl[Nat](n) }

// Local definitions are lets: the kernel sees their values.
theorem Let() Eq[Nat](Nat.Zero, Nat.Zero) {
	exact func() { z := Nat.Zero; Eq.Refl[Nat, z] }
}

#check double
