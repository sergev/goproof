package p

// Explicit versions of parts of examples/: what M4 checks, with
// eliminators instead of switch and tactics, and implicit arguments given.

// eq.gp: symmetry and transitivity, by the eliminator of Eq.
theorem Symm[u Level, A Sort(u), a, b A](h a == b) b == a {
	exact Eq.Rec[A, a, func(x A, _ a == x) { x == a }](Eq.Refl[A, a])[b](h)
}

theorem Trans[u Level, A Sort(u), a, b, c A](h1 a == b, h2 b == c) a == c {
	exact Eq.Rec[A, b, func(x A, _ b == x) { a == x }](h1)[c](h2)
}

theorem Congr[A, B Type, a, b A](f func(A) B, h a == b) f(a) == f(b) {
	exact Eq.Rec[A, a, func(x A, _ a == x) { f(a) == f(x) }](Eq.Refl[B, f(a)])[b](h)
}

// nat.gp: addition by the eliminator of Nat.
func add(m, n Nat) Nat {
	Nat.Rec[func(k Nat) { Nat }](m, func(k, ih Nat) { Nat.Succ(ih) }, n)
}

theorem AddZero(n Nat) add(n, 0) == n { exact Eq.Refl[Nat, n] }

theorem AddSucc(m, n Nat) add(m, Nat.Succ(n)) == Nat.Succ(add(m, n)) {
	exact Eq.Refl[Nat, Nat.Succ(add(m, n))]
}

theorem AddFour() add(2, 2) == 4 { exact Eq.Refl[Nat, 4] }

// By induction, through the eliminator.
theorem ZeroAdd(n Nat) add(0, n) == n {
	exact Nat.Rec[func(k Nat) { add(0, k) == k }](
		Eq.Refl[Nat, 0],
		func(k Nat, ih add(0, k) == k) { Congr[Nat, Nat, add(0, k), k](Nat.Succ, ih) },
		n,
	)
}

// vec.gp: an inductive family.
type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

func single[A Type](x A) Vec[A](1) { Vec.Cons[A, 0](x, Nil) }

func pair[A Type](x, y A) Vec[A](2) { Vec.Cons[A, 1](x, single[A](y)) }

// logic.gp: propositional logic, by constructors and eliminators.
theorem AndComm(a, b Prop, h a && b) b && a { exact {h.right, h.left} }

theorem OrComm(a, b Prop, h a || b) b || a {
	exact Or.Rec[a, b, func(_ a || b) { b || a }](func(ha a) { Inr(ha) }, func(hb b) { Inl(hb) }, h)
}

theorem ModusPonens(a, b Prop, f a -> b, x a) b { exact f(x) }

theorem Contra(a Prop, h a, hn !a) False { exact hn(h) }

theorem ExFalso(a Prop, h False) a { exact False.Rec[func(_ False) { a }](h) }

theorem IffSymm(a, b Prop, h a <-> b) b <-> a { exact {h.mpr, h.mp} }

theorem ExistsWeaken(p, q func(Nat) Prop, f forall(n Nat) p(n) -> q(n), h exists(n Nat) p(n)) exists(n Nat) q(n) {
	exact Exists.Rec[Nat, p, func(_ exists(n Nat) p(n)) { exists(n Nat) q(n) }](
		func(w Nat, hw p(w)) { Exists.Intro[Nat, q](w, f(w, hw)) },
		h,
	)
}

// bool.gp: Booleans.
theorem NotNot(b Bool) not(not(b)) == b {
	exact Bool.Rec[func(c Bool) { not(not(c)) == c }](Eq.Refl[Bool, false], Eq.Refl[Bool, true], b)
}

theorem AndTrue() and(true, true) == true { exact Eq.Refl[Bool, true] }

#eval add(20, 22)
#eval pair[Nat](1, 2)
