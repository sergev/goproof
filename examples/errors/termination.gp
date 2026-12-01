// errorcheck

package p

// §6.9: recursion that never decreases.
func loop(n Nat) Nat {
    loop(n)                                   // ERROR "termination"
}

// §6.9: a recursive call on a larger value.
func up(n Nat) Nat {
    switch n {
    case Zero:    0
    case Succ(k): up(Succ(Succ(k)))           // ERROR "termination"
    }
}

// §6.9: a decreasing clause whose obligation is false.
func grow(n Nat) Nat decreasing n {
    if h := n == 0 { 0 } else { grow(n + 1) } // ERROR "n \+ 1 < n"
}

// §6.9: a theorem may not prove itself.
theorem circular(n Nat) n == n {
    exact circular(n)                         // ERROR "termination"
}
