package examples

func negb(b Bool) Bool {
    switch b {
    case true:  false
    case false: true
    }
}

theorem NegbNegb(b Bool) negb(negb(b)) == b {
    cases b
    all { rfl }
}

// Matching on two values at once, with a default case.
func beqNat(m, n Nat) Bool {
    switch m, n {
    case Zero, Zero:       true
    case Succ(i), Succ(j): beqNat(i, j)
    default:               false
    }
}

theorem BeqRefl(n Nat) beqNat(n, n) == true {
    induction n {
    case Zero:        rfl
    case Succ(k, ih): exact ih
    }
}

// Alternatives in one case.
func small(n Nat) Bool {
    switch n {
    case Zero | Succ(Zero): true
    default:                false
    }
}

// if takes a decidable proposition...
func max(m, n Nat) Nat {
    if m <= n { n } else { m }
}

// ...and a Bool condition b means b == true.
func pick(m, n Nat) Nat {
    if beqNat(m, n) { 0 } else { 1 }
}

theorem TwoPlusTwo() 2 + 2 == 4 {
    decide
}

#eval and(true, negb(false))     // true
#eval max(3, 7)                  // 7
#eval small(1)                   // true
#eval decide(3 < 2)              // false
