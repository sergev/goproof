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
