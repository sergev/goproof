// errorcheck

// Errors of @derive (spec §6.10).

package derive

// Only DecidableEq and Inhabited can be derived.
@derive(Monoid) // ERROR "@derive cannot derive Monoid: it derives DecidableEq and Inhabited"
type A inductive {
	A1
}

// Only types with constructors.
@derive(DecidableEq) // ERROR "@derive applies only to inductive types and structures"
func f() Nat { 0 }

@derive(Inhabited) // ERROR "@derive\(Inhabited\): Never has no constructor"
type Never inductive {
}

// Every constructor needs a value of the type itself.
@derive(Inhabited) // ERROR "@derive\(Inhabited\): no constructor of Stream has fields that all have a Default value"
type Stream inductive {
	Cons(x Nat, s Stream)
}

// A field without decidable equality.
@derive(DecidableEq) // ERROR "@derive\(DecidableEq\): cannot derive DecidableEq\[Fn\]"
type Fn inductive {
	Mk(f func(n Nat) Nat)
}

// Indexed families are not supported.
@derive(DecidableEq) // ERROR "@derive\(DecidableEq\): Vec is an inductive family"
type Vec inductive(n Nat) {
	Nil                   : Vec(0)
	Cons(x Nat, v Vec(n)) : Vec(n + 1)
}

// Twice.
@derive(Inhabited, Inhabited) // ERROR "Inhabited derived twice"
type B inductive {
	B1
}
