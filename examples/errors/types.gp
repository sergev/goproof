// errorcheck

package p

// §7.4: a proof term of the wrong type.
theorem wrongTerm(a, b Nat, h a == b) b == a {
    exact h                                   // ERROR "type mismatch"
}

// §6.5: a func whose result is a proposition must be a theorem.
func proofFunc(n Nat) n == n {                // ERROR "use theorem"
    proof { rfl }
}

// §6.6: a theorem's statement must be a proposition.
theorem notProp(n Nat) Nat {                  // ERROR "not a proposition"
    exact n
}

// §5.7: logical operators take propositions.
func andNat(n Nat) Prop { n && True }         // ERROR "not a proposition"

// §5.6: a conversion with no coercion, and one with two arguments.
func badConv() Nat { Nat(True) }              // ERROR "cannot convert"
func twoArgs() Nat { Nat(1, 2) }              // ERROR "one argument"

// §5.10: destructuring needs a single-constructor type.
func split(n Nat) Nat {
    a, b := n                                 // ERROR "single-constructor"
    a
}

// §5.11: the condition of if must be decidable.
func undecidable(p Prop) Nat {
    if p { 0 } else { 1 }                     // ERROR "Decidable"
}
