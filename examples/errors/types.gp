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

// §5.6: a conversion with no coercion.
func badConv() Nat { Nat(True) }              // ERROR "cannot convert"
