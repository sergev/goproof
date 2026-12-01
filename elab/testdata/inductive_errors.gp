// errorcheck

package p

// §8.4: strict positivity.
type Bad inductive {
	Mk(f func(Bad) Nat) // ERROR "non-positive"
}

// §6.7.2: no nested occurrences.
type Tree inductive {
	Node(children List[Tree]) // ERROR "nested"
}

// §6.7.2: with indices, the constructor result type is required.
type Vec[A Type] inductive(n Nat) {
	Nil                     // ERROR "result type"
	Cons(x A, xs Vec[A](n)) : Vec[A](Nat.Succ(n))
}

// §6.7.2: mutually inductive types have the same parameters.
type Even[A Type] inductive { // ERROR "same parameters"
	Zero
	Succ(o Odd)
}

type Odd inductive {
	Succ(e Even[Nat])
}

// §6.7.2: and the same universe.
type P inductive Prop { // ERROR "same universe"
	Mk(q Q)
}

type Q inductive Type {
	Mk(p P)
}

// §8.4: a field may not live in a larger universe than its type.
type Big inductive Type {
	Mk(t Type) // ERROR "universe"
}

// A constructor must build its own type.
type Other inductive {
	Mk : Nat // ERROR "constructor must end in its type"
}

// The universe must be a universe.
type NotSort inductive Nat { // ERROR "must be Prop, Type, or Sort"
	Mk
}

// §8.3: there is no Type : Type.
func typeInType() Type { Type } // ERROR "type mismatch"
