// errorcheck

package p

// §6.6: sorry is accepted with a warning, in tactics and in terms.
theorem later(n Nat) n + 0 == n {
    sorry                                     // WARNING "sorry"
}

func undefined(n Nat) Nat {
    sorry                                     // WARNING "sorry"
}
