// errorcheck

package p

// §5.9: the elements of a list literal have no keys.
func keyed() List[Nat] { List[Nat]{x: 1} } // ERROR "a list literal has no keys"

// §5.9: every element has the element type.
func wrong() List[Nat] { List[Nat]{1, true} } // ERROR "type mismatch"

// §5.9: an empty literal needs its element type.
func empty() Prop { List{} == List{} } // ERROR "cannot infer"

func use[A Type](x A) Nat { 0 }

// §5.9: {…} needs a type, given or expected.
func untyped() Nat { use({1}) } // ERROR "cannot infer"

// §5.9: a literal of another type is a constructor.
func notList() Nat { {1} } // ERROR "Nat is not a type with one constructor"

// §5.11: a list pattern matches an exact length; the others are missing.
func miss(xs List[Nat]) Nat {
	switch xs { // ERROR "missing case Cons\(_, Cons\(_, _\)\)"
	case {}:  0
	case {x}: x
	}
}

func redundant(xs List[Nat]) Nat {
	switch xs {
	case {}:     0
	case _:      1
	case {x, y}: 2 // ERROR "case can never match"
	}
}

// §5.11: destructuring a list is not exhaustive.
func destr(xs List[Nat]) Nat {
	a, b := xs // ERROR "missing case \{\}"
	a + b
}

// §5.11: a missing list of known length is shown as a literal.
func missOne(xs List[Nat]) Nat {
	switch xs { // ERROR "missing case \{_\}"
	case Nil:                 0
	case Cons(x, Cons(y, _)): 1
	}
}
