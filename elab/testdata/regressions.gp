package regressions

// Bugs found by porting Theorem Proving in Lean 4 (examples/tpil).

// calc on Nat: a < step followed by a <= step, and a <= step whose left
// side is x + 1.
theorem CalcLtLe(a, b, c, d Nat, h1 a == b, h2 b <= c, h3 c + 1 < d) a < d {
	calc {
		a == b     : h1
		_ < b + 1  : Nat.LtSuccSelf(b)
		_ <= c + 1 : Nat.SuccLeSucc(b, c, h2)
		_ < d      : h3
	}
}

theorem CalcSuccLe(b, c Nat, h b + 1 <= c) b < c + 1 {
	calc {
		b < b + 1  : Nat.LtSuccSelf(b)
		_ <= c     : h
		_ <= c + 1 : proof { omega }
	}
}

// A switch on two values of one indexed family solves the index equation
// between them.
type Vect[A Type] inductive(n Nat) {
	Nil                      : Vect[A](0)
	Cons(a A, as Vect[A](n)) : Vect[A](n + 1)
}

func Zip[n Nat](v, w Vect[Nat](n)) Vect[Nat](n) {
	switch v, w {
	case Nil, Nil:                 Vect.Nil
	case Cons(a, as), Cons(b, bs): Vect.Cons(a+b, Zip(as, bs))
	}
}

#eval Zip(Vect.Cons(1, Cons(2, Nil)), Vect.Cons(10, Cons(20, Nil)))

// [A, B C], with several names, gives each its instance.
type Inh[A Type] interface {
	Dflt A
}

instance InhNat Inh[Nat] {Dflt: 0}

instance InhBool Inh[Bool] {Dflt: true}

instance InhProd[A, B Inh] Inh[Prod[A, B]] {Dflt: {Dflt, Dflt}}

func Two[A, B Inh]() Prod[A, B] { {Dflt, Dflt} }

// A conversion through an instantiated generic type.
func L() List[Nat] { List[Nat](Nil) }

#eval Prod[Nat, Bool](Dflt)
#eval Two[A: Bool, B: Nat]

// contradiction with different literals.
theorem Lits(n Nat, h 2 + 5 == 4) n == 9 { contradiction }

// simp takes the branch of an if whose condition is a hypothesis.
func g1(x Nat) Nat { if x > 0 { x + 1 } else { x + 2 } }

theorem IfHyp(x Nat, h x > 0) g1(x) == x + 1 {
	unfold g1
	simp h
}

theorem IfNotHyp(x Nat, h !(x > 0)) g1(x) == x + 2 {
	unfold g1
	simp h
}

// Directives see the variables they mention.
var [p, q Prop]

theorem T1[a, b Prop](ha a, hb b) a { exact ha }

#check T1[p, q]

// A theorem with implicit parameters is a value of a type written with
// them.
type Symmetric[T Type, r func(T, T) Prop] struct Prop {
	symm forall[x, y T]() r(x, y) -> r(y, x)
}

theorem EqSymm[A Type, a, b A](h a == b) b == a { exact h.Symm() }

theorem EqSymmetric[A Type]() Symmetric[A, func(x, y A) { x == y }] {
	exact {EqSymm}
}
