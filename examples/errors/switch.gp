// errorcheck

package p

// §5.11: a switch must cover every value.
func pred(n Nat) Nat {
	switch n { // ERROR "missing case (Zero|0)"
	case Succ(k): k
	}
}

// §5.11: alternatives must bind the same names.
func alt(m, n Nat) Nat {
	switch m, n {
	case Zero, k | Succ(_), Zero: 0 // ERROR "same names"
	default:                      1
	}
}

// §5.11: one pattern per value.
func count(n Nat) Nat {
	switch n {
	case Zero, Zero: 0 // ERROR "2 patterns for 1 value"
	default:         1
	}
}

// §5.10: destructuring needs a single-constructor type.
func split(n Nat) Nat {
	a, b := n // ERROR "single-constructor"
	a
}
