package examples

// Mutually recursive functions: no keyword is needed, the cycle is found
// by the checker.

func isEven(n Nat) Bool {
    switch n {
    case Zero:    true
    case Succ(k): isOdd(k)
    }
}

func isOdd(n Nat) Bool {
    switch n {
    case Zero:    false
    case Succ(k): isEven(k)
    }
}

// The same function with literal and n + k patterns.
func even2(n Nat) Bool {
    switch n {
    case 0:     true
    case 1:     false
    case k + 2: even2(k)
    }
}

// Mutually inductive predicates.

type Even inductive(n Nat) Prop {
    Zero              : Even(0)
    Succ(h Odd(n))    : Even(n + 1)
}

type Odd inductive(n Nat) Prop {
    Succ(h Even(n))   : Odd(n + 1)
}

// Mutually recursive theorems: proofs by mutual induction.

theorem EvenOfIsEven(n Nat, h isEven(n) == true) Even(n) {
    cases n {
    case Zero:    exact Even.Zero
    case Succ(k): exact Even.Succ(OddOfIsOdd(k, h))
    }
}

theorem OddOfIsOdd(n Nat, h isOdd(n) == true) Odd(n) {
    cases n {
    case Zero:    contradiction           // h: isOdd(Zero) == true, i.e. false == true
    case Succ(k): exact Odd.Succ(EvenOfIsEven(k, h))
    }
}

theorem EvenFour() Even(4) {
    apply Even.Succ
    apply Odd.Succ
    apply Even.Succ
    apply Odd.Succ
    exact Even.Zero
}

// Proof by computation: the checker evaluates isEven(10).
theorem EvenTen() Even(10) {
    exact EvenOfIsEven(10, proof { rfl })
}

// No constructor of Odd produces Odd(0), so cases leaves no goals.
theorem NotOddZero() !Odd(0) {
    intro h
    cases h
}
