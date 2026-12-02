// Theorem Proving in Lean 4, "Induction and Recursion": dependent pattern
// matching.
package recursion

type Vect[A Type] inductive(n Nat) {
	Nil                      : Vect[A](0)
	Cons(a A, as Vect[A](n)) : Vect[A](n + 1)
}

// Inaccessible patterns: the index of ImageOf is determined by the
// constructor, so the pattern for b is not written.
type ImageOf[A, B Type, f func(A) B] inductive(b B) {
	Imf(a A) : ImageOf[A, B, f](f(a))
}

var [A, B, C Type, n Nat]

// The Nil case is impossible, so one case covers every value.
func (v Vect[A](n + 1)) Head() A {
	switch v {
	case Cons(a, _): a
	}
}

func (v Vect[A](n + 1)) Tail() Vect[A](n) {
	switch v {
	case Cons(_, as): as
	}
}

theorem (v Vect[A](n + 1)) Eta() Vect.Cons(v.Head(), v.Tail()) == v {
	exact switch v {
	case Cons(_, _): Eq.Refl
	}
}

// A switch on v and w together does not yet solve the index equation
// between them (see README); a nested switch does.
func (v Vect[A](n)) Map(f func(A, B) C, w Vect[B](n)) Vect[C](n) {
	switch v {
	case Nil: Nil
	case Cons(a, as):
		switch w {
		case Cons(b, bs): Cons(f(a, b), as.Map(f, bs))
		}
	}
}

func (v Vect[A](n)) Zip(w Vect[B](n)) Vect[Prod[A, B]](n) {
	switch v {
	case Nil: Nil
	case Cons(a, as):
		switch w {
		case Cons(b, bs): Cons({a, b}, as.Zip(bs))
		}
	}
}

// The book's tailAux, by CasesOn and NoConfusion, as tail compiles.
func TailAux[m Nat](v Vect[A](m), h m == n + 1) Vect[A](n) {
	Vect.CasesOn[motive: func(x Nat, _ Vect[A](x)) { x == n + 1 -> Vect[A](n) }](
		v,
		func(h 0 == n + 1) { Nat.NoConfusion(h) },
		func[k Nat](a A, as Vect[A](k), h k + 1 == n + 1) {
			Nat.NoConfusion(h, func(h1 k == n) { Cast(CongrArg(Vect[A], h1), as) })
		},
		h,
	)
}

func Inverse[f func(A) B](b B, im ImageOf[A, B, f](b)) A {
	switch im {
	case Imf(a): a
	}
}

func (v Vect[A](n)) AddV[_ Add[A]](w Vect[A](n)) Vect[A](n) {
	switch v {
	case Nil: Nil
	case Cons(a, as):
		switch w {
		case Cons(b, bs): Cons(a+b, as.AddV(bs))
		}
	}
}
