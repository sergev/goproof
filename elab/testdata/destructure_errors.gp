// errorcheck

package p

// §5.10: destructuring needs a single-constructor type.
func split(n Nat) Nat {
	a, b := n // ERROR "single-constructor"
	a
}

// §8.4: a proof of an existential cannot be taken apart to compute data.
func witness(h exists(n Nat) n > 0) Nat {
	n, _ := h // ERROR "Prop"
	n
}

func names(p Prod[Nat, Nat]) Nat {
	a, b, c := p // ERROR "Mk has 2 fields, but the pattern gives 3|cannot take apart"
	a
}
