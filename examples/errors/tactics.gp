// errorcheck

package p

var [P, Q Prop]

type Even inductive(n Nat) Prop {
    Zero            : Even(0)
    Step(h Even(n)) : Even(n + 2)
}

// §7.1: goals left at the end of the block.
theorem unsolved(hp P, hq Q) P && Q {
    constructor
    exact hp
}                                             // ERROR "unsolved goals"

// §7.1: a tactic with no goals left.
theorem noGoals(hp P) P {
    exact hp
    exact hp                                  // ERROR "no goals"
}

// §7.4: rfl on terms that are not definitionally equal.
theorem notRfl(n Nat) n + 0 == 0 + n {
    rfl                                       // ERROR "not definitionally equal"
}

// §7.4: rewrite with a left-hand side that does not occur.
theorem rewriteMiss(a, b Nat, h a == b) b == b {
    rewrite h                                 // ERROR "did not find"
}

// §7.4: apply with a conclusion that does not match.
theorem applyMismatch(hp P) Q {
    apply hp                                  // ERROR "cannot apply"
}

// §7.4: intro on a target with no parameters.
theorem introTooMany(hp P) P {
    intro x                                   // ERROR "nothing to introduce"
}

// §7.4: show with a different target.
theorem showMismatch(n Nat) n == n {
    show n == 0                               // ERROR "not definitionally equal"
}

// §7.4: contradiction with a consistent context.
theorem noContradiction(hp P) Q {
    contradiction                             // ERROR "no contradiction"
}

// §7.4: exists with a witness of the wrong type.
theorem existsWrong() exists(n Nat) n == n {
    exists true                               // ERROR "type mismatch"
}

// §7.4: left on a type that does not have two constructors.
theorem leftWrong(hp P) P {
    left                                      // ERROR "two constructors"
}

// §7.4: unfold of a name that does not occur.
func double(n Nat) Nat { n + n }

theorem unfoldMissing(n Nat) n == n {
    unfold double                             // ERROR "does not occur"
}

// §7.4: revert of a name that is not in the context.
theorem revertMissing(n Nat) n == n {
    revert m                                  // ERROR "not in the context"
}

// §7.5: a case block must list every possible constructor...
theorem casesMissing(h P || Q) Q || P {
    cases h {                                 // ERROR "missing case Inr"
    case Inl(hp): right; exact hp
    }
}

// ...and only possible ones.
theorem casesImpossible(h Even(1)) P {
    cases h {
    case Zero: contradiction                  // ERROR "impossible"
    }
}

// §7.5: induction needs a variable of an inductive type.
theorem inductionProp(hp P) P {
    induction hp                              // ERROR "not an inductive type"
}

// §7.6: a calc step with a proof of the wrong relation.
theorem calcMismatch(a, b, c Nat, h1 a == b, h2 b == c) a == c {
    calc {
        a == b : h1
        _ == c : h1                           // ERROR "type mismatch"
    }
}
