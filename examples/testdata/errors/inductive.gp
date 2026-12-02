// errorcheck

package p

// §8.4: strict positivity.
type Bad inductive {
	Mk(f func(Bad) Nat) // ERROR "non-positive"
}

// §6.7.2: a nested occurrence may mention only the group's parameters.
type Tagged[A Type, tag Nat] inductive {
	Mk(x A)
}

type Tree inductive {
	Node(children func(n Nat) Tagged[Tree, n]) // ERROR "nested occurrence Tagged is not supported: it mentions a bound variable"
}

// §6.7.2: with indices, the constructor result type is required.
type Vec[A Type] inductive(n Nat) {
	Nil                     // ERROR "result type"
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

// §6.7.2: mutually inductive types have the same parameters.
type Even[A Type] inductive { // ERROR "same parameters"
	Zero
	Succ(o Odd)
}

type Odd inductive {
	Succ(e Even[Nat])
}

// §6.2: a cycle may not mix types and functions.
type Loop inductive { // ERROR "cycle"
	Mk(n Nat, w Wrap(n))
}

func Wrap(n Nat) Type { Loop }

// §6.7.3: structures and interfaces are not recursive.
type Stream struct { // ERROR "Stream cannot contain Stream"
	head Nat
	tail func(u Nat) Stream
}

type Self[M Type] interface { // ERROR "Self cannot contain Self"
	next(a M) Self[M]
}
