// errorcheck

package p

// §8.4: a proof of an existential cannot be taken apart to compute data.
func witness(h exists(n Nat) n > 0) Nat {
    n, _ := h                                 // ERROR "Prop"
    n
}

// §8.4: nor can a proof of a disjunction.
func side(h True || True) Bool {
    switch h {                                // ERROR "Prop"
    case Inl(_): true
    case Inr(_): false
    }
}
