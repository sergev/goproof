package examples

// Well-founded recursion. The measure b decreases at each call: the
// obligation a % b < b, given h: !(b == 0), is discharged by the default
// tactic.
func gcd(a, b Nat) Nat decreasing b {
    if h := b == 0 { a } else { gcd(b, a % b) }
}

theorem GcdZero(a Nat) gcd(a, 0) == a {
    unfold gcd
    rfl
}

// The obligation n / 2 < n, given h: !(n < 2), proved explicitly.
func log2(n Nat) Nat decreasing n proof { omega } {
    if h := n < 2 { 0 } else { log2(n / 2) + 1 }
}

// A lexicographic measure. It is parenthesized because the measure is a
// header context.
func ack(m, n Nat) Nat decreasing ({m, n}) {
    switch m, n {
    case Zero, _:          n + 1
    case Succ(i), Zero:    ack(i, 1)
    case Succ(i), Succ(j): ack(i, ack(Succ(i), j))
    }
}

#eval gcd(12, 18)      // 6
#eval log2(1000)       // 9
#eval ack(2, 3)        // 9
