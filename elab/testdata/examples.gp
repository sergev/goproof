package p

// Parts of examples/, as M5 checks them: with eliminators instead of
// switch and tactics. Implicit arguments are inferred, except the motives
// of eliminators, which are given, and a few kept explicit on purpose.

// eq.gp: symmetry and transitivity, by the eliminator of Eq.
var [u Level]
var [A Sort(u)]
var [a, b, c A]

theorem Symm(h a == b) b == a {
	exact Eq.Rec[motive: func(x A, _ a == x) { x == a }](Refl, h)
}

theorem Trans(h1 a == b, h2 b == c) a == c {
	exact Eq.Rec[motive: func(x A, _ b == x) { a == x }](h1, h2)
}

theorem Congr[S, T Type, x, y S](f func(S) T, h x == y) f(x) == f(y) {
	exact Eq.Rec[motive: func(z S, _ x == z) { f(x) == f(z) }](Refl, h)
}

// The explicit form still works.
theorem SymmExplicit[v Level, T Sort(v), x, y T](h x == y) y == x {
	exact Eq.Rec[T, x, func(z T, _ x == z) { z == x }](Eq.Refl[T, x])[y](h)
}

// nat.gp: addition by the eliminator of Nat.
func add(m, n Nat) Nat {
	Nat.Rec[motive: func(k Nat) { Nat }](m, func(k, ih) { Nat.Succ(ih) }, n)
}

theorem AddZero(n Nat) add(n, 0) == n { exact Refl }

theorem AddSucc(m, n Nat) add(m, Nat.Succ(n)) == Nat.Succ(add(m, n)) { exact Refl }

theorem AddFour() add(2, 2) == 4 { exact Refl }

// By induction, through the eliminator.
theorem ZeroAdd(n Nat) add(0, n) == n {
	exact Nat.Rec[motive: func(k Nat) { add(0, k) == k }](
		Refl,
		func(k, ih) { Congr(Nat.Succ, ih) },
		n,
	)
}

// vec.gp: an inductive family.
type Vec[E Type] inductive(n Nat) {
	Nil                     : Vec[E](0)
	Cons(x E, xs Vec[E](n)) : Vec[E](n + 1)
}

func single[E Type](x E) Vec[E](1) { Vec.Cons(x, Nil) }

func pair[E Type](x, y E) Vec[E](2) { Vec.Cons(x, single(y)) }

// logic.gp: propositional logic, by constructors and eliminators.
var [P, Q Prop]

theorem AndComm(h P && Q) Q && P { exact {h.right, h.left} }

theorem OrComm(h P || Q) Q || P {
	exact Or.Rec[motive: func(_ P || Q) { Q || P }](func(hp) { Inr(hp) }, func(hq) { Inl(hq) }, h)
}

theorem ModusPonens(f P -> Q, x P) Q { exact f(x) }

theorem Contra(h P, hn !P) False { exact hn(h) }

theorem ExFalso(h False) P { exact False.Rec[motive: func(_ False) { P }](h) }

theorem IffSymm(h P <-> Q) Q <-> P { exact {h.mpr, h.mp} }

theorem ExistsWeaken(p, q func(Nat) Prop, f forall(n) p(n) -> q(n), h exists(n) p(n)) exists(n) q(n) {
	exact Exists.Rec[motive: func(_ exists(n) p(n)) { exists(n) q(n) }](
		func(w, hw) { {w, f(w, hw)} },
		h,
	)
}

// bool.gp: Booleans.
theorem NotNot(d Bool) not(not(d)) == d {
	exact Bool.Rec[motive: func(e Bool) { not(not(e)) == e }](Refl, Refl, d)
}

theorem AndTrue() and(true, true) == true { exact Refl }

#eval add(20, 22)
#eval pair(1, 2)
#print Symm
#print ZeroAdd
#print ExistsWeaken
