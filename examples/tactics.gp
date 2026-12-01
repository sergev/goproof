package examples

// One example of every tactic and combinator of the spec (§7).

import . "std/classical"

var [P, Q, R Prop]

// intro, apply, exact
theorem ApplyDemo(hpq P -> Q, hqr Q -> R) P -> R {
    intro hp
    apply hqr
    apply hpq
    exact hp
}

// intro with a pattern; constructor; focus blocks
theorem ConstructorDemo() P && Q -> Q && P {
    intro {hp, hq}
    constructor
    { exact hq }
    { exact hp }
}

// left, right, assumption; try with an alternative
theorem TryDemo(hp P) Q || P {
    try { left; assumption } else { right; assumption }
}

// exists: supplies the witness, then closes add(2, 2) == 4 by rfl
theorem ExistsDemo() exists(n Nat) add(n, n) == 4 {
    exists 2
}

// rewrite left to right, and right to left at a hypothesis
theorem RewriteDemo(a, b, c Nat, h1 a == b, h2 add(b, c) == 0) add(a, c) == 0 {
    rewrite h1
    exact h2
}

theorem RewriteAtDemo(a, b, c Nat, h1 a == b, h2 add(b, c) == 0) add(a, c) == 0 {
    rewrite <-h1 at h2
    exact h2
}

// unfold, show, rfl
theorem UnfoldDemo(n Nat) add(n, Succ(Zero)) == Succ(n) {
    unfold add
    show Nat.Succ(add(n, Zero)) == Nat.Succ(n)
    rfl
}

// contradiction, exfalso
theorem ContradictionDemo(n Nat, h Nat.Succ(n) == Zero) P {
    contradiction
}

theorem ExfalsoDemo(hp P, hnp !P) Q {
    exfalso
    exact hnp(hp)
}

// induction with generalizing: the induction hypothesis must hold for
// every accumulator m.
func addAcc(m, n Nat) Nat {
    switch n {
    case Zero:    m
    case Succ(k): addAcc(Succ(m), k)
    }
}

theorem AddAccEq(m, n Nat) addAcc(m, n) == add(m, n) {
    induction n generalizing m {
    case Zero:
        rfl
    case Succ(k, ih):
        show addAcc(Succ(m), k) == Succ(add(m, k))
        rewrite ih(Succ(m))
        exact SuccAdd(m, k)
    }
}

// revert
theorem RevertDemo(n Nat, h n == 0) add(n, 0) == 0 {
    revert h
    intro h'
    rewrite h'
}

// calc
theorem CalcDemo(a, b Nat, h a == b) add(a, 0) == add(0, b) {
    calc {
        add(a, 0) == a         : AddZero(a)
        _         == b         : h
        _         == add(0, b) : ZeroAdd(b).Symm()
    }
}

// Local definitions: a hypothesis, and one proved by a nested tactic block
theorem LocalDemo(hpq P -> Q, hp P) Q && P {
    hq := hpq(hp)
    var both Q && P = proof {
        constructor
        { exact hq }
        { exact hp }
    }
    exact both
}

// for: repeat until the block fails (here, when no goals are left)
theorem ForDemo(hp P, hq Q, hr R) P && Q && R {
    for { try { constructor } else { assumption } }
}

// all, and a case block with default
theorem AllDemo(b Bool) negb(negb(negb(b))) == negb(b) {
    cases b
    all { rfl }
}

theorem DefaultDemo(b Bool) and(b, true) == b {
    cases b {
    case true: rfl
    default:   rfl
    }
}

// simp only, at a hypothesis
theorem SimpAtDemo(n Nat, h add(Zero, n) == 5) n == 5 {
    simp only ZeroAdd at h
    exact h
}

// decide
theorem DecideDemo() 10 % 3 == 1 {
    decide
}

// omega
theorem OmegaDemo(a, b Nat, h a < b) a + 1 <= b {
    omega
}

// A dot import: Em is classical.Em.
theorem EmDemo() P || !P {
    exact Em(P)
}

// sorry: accepted with a warning, and reported by #axioms.
theorem SorryDemo(n Nat) add(n, n) == mul(2, n) {
    sorry
}

#axioms SorryDemo      // SorryAx
