// Theorem Proving in Lean 4, "Inductive Types": enumerated types, and
// constructors with arguments.
package indtypes

// Enumerated types.

type Weekday inductive {
	Sunday
	Monday
	Tuesday
	Wednesday
	Thursday
	Friday
	Saturday
}

func NumberOfDay(d Weekday) Nat {
	switch d {
	case Sunday:    1
	case Monday:    2
	case Tuesday:   3
	case Wednesday: 4
	case Thursday:  5
	case Friday:    6
	case Saturday:  7
	}
}

#eval NumberOfDay(Weekday.Sunday)  // 1
#eval NumberOfDay(Weekday.Monday)  // 2
#eval NumberOfDay(Weekday.Tuesday) // 3

// Methods take the place of the namespace Weekday.

func (d Weekday) Next() Weekday {
	switch d {
	case Sunday:    Monday
	case Monday:    Tuesday
	case Tuesday:   Wednesday
	case Wednesday: Thursday
	case Thursday:  Friday
	case Friday:    Saturday
	case Saturday:  Sunday
	}
}

func (d Weekday) Previous() Weekday {
	switch d {
	case Sunday:    Saturday
	case Monday:    Sunday
	case Tuesday:   Monday
	case Wednesday: Tuesday
	case Thursday:  Wednesday
	case Friday:    Thursday
	case Saturday:  Friday
	}
}

#eval Weekday.Tuesday.Next().Next()     // Weekday.Thursday
#eval Weekday.Tuesday.Previous().Next() // Weekday.Tuesday

theorem NextPreviousTuesday() Weekday.Tuesday.Previous().Next() == Weekday.Tuesday {
	rfl
}

// By a switch in the proof term: one case per day.
theorem (d Weekday) NextPrevious() d.Previous().Next() == d {
	exact switch d {
	case Sunday:    Eq.Refl
	case Monday:    Eq.Refl
	case Tuesday:   Eq.Refl
	case Wednesday: Eq.Refl
	case Thursday:  Eq.Refl
	case Friday:    Eq.Refl
	case Saturday:  Eq.Refl
	}
}

// By tactics: cases d <;> rfl.
theorem (d Weekday) NextPreviousTac() d.Previous().Next() == d {
	cases d
	all { rfl }
}

// Bool, as a user type.

type MyBool inductive {
	False
	True
}

func (a MyBool) And(b MyBool) MyBool {
	switch a {
	case True:  b
	case False: MyBool.False
	}
}

func (a MyBool) Or(b MyBool) MyBool {
	switch a {
	case True:  MyBool.True
	case False: b
	}
}

func (a MyBool) Not() MyBool {
	switch a {
	case True:  MyBool.False
	case False: MyBool.True
	}
}

theorem (a MyBool) NotNot() a.Not().Not() == a {
	cases a
	all { rfl }
}

// Constructors with arguments.

type MyProd[A, B Type] inductive {
	Mk(fst A, snd B)
}

func (p MyProd[A, B]) Fst[A, B Type]() A {
	switch p {
	case Mk(a, _): a
	}
}

func (p MyProd[A, B]) Snd[A, B Type]() B {
	switch p {
	case Mk(_, b): b
	}
}

type Sum[A, B Type] inductive {
	Inl(a A)
	Inr(b B)
}

// The book's examples use CasesOn directly, with the motive given.
func ProdExample(p Prod[Bool, Nat]) Nat {
	Prod.CasesOn[motive: func(_ Prod[Bool, Nat]) { Nat }](
		p,
		func(b Bool, n Nat) {
			if b { 2 * n } else { 2*n + 1 }
		},
	)
}

#eval ProdExample({true, 3})  // 6
#eval ProdExample({false, 3}) // 7

func SumExample(s Sum[Nat, Nat]) Nat {
	Sum.CasesOn[motive: func(_ Sum[Nat, Nat]) { Nat }](s, func(n Nat) { 2 * n }, func(n Nat) { 2*n + 1 })
}

#eval SumExample(Sum.Inl(3)) // 6
#eval SumExample(Sum.Inr(3)) // 7

// Structures.

type Color struct {
	red, green, blue Nat
}

func Yellow() Color { Color{255, 255, 0} }

#eval Yellow.red // 255

// A structure with a law: the carrier is a field, so this is not a class.
type Semigroup[u Level] struct {
	carrier  Type(u)
	mul      func(a, b carrier) carrier
	mulAssoc forall(a, b, c carrier) mul(mul(a, b), c) == mul(a, mul(b, c))
}

func NatAddSemigroup() Semigroup[u: 0] {
	{Nat, func(a, b Nat) { a + b }, func(a, b, c Nat) { a.AddAssoc(b, c) }}
}

// Sigma, Option, and Inhabited.

type MySigma[A Type, B func(A) Type] inductive {
	Mk(a A, b B(a))
}

type Option[A Type] inductive {
	None
	Some(a A)
}

type MyInhabited[A Type] inductive {
	Mk(a A)
}

func (o Option[A]) GetD[A Type](d A) A {
	switch o {
	case None:    d
	case Some(a): a
	}
}

#eval Option.Some(3).GetD(0) // 3
