// errorcheck

package p

var [P, Q Prop]

// §7.1: goals left at the end of a block.
theorem unsolved(hp P) P {
	exact proof {
	} // ERROR "unsolved goals"
}

// §7.1: a tactic with no goals left.
theorem noGoals(hp P) P {
	exact hp
	exact hp // ERROR "no goals"
}

// §5.13: a proof needs its statement.
#check proof { exact True.Intro } // ERROR "cannot infer what the proof proves"

// An error in a term of a tactic.
theorem wrong(hp P) Q {
	exact hp // ERROR "type mismatch"
}

// §7.4: rfl on terms that are not definitionally equal.
theorem notRfl(n Nat) n + 0 == 0 + n {
	rfl // ERROR "not definitionally equal"
}

// §7.4: apply with a conclusion that does not match.
theorem applyMismatch(hp P) Q {
	apply hp // ERROR "cannot apply"
}

// §7.4: intro on a target with no parameters.
theorem introTooMany(hp P) P {
	intro x // ERROR "nothing to introduce"
}

// §7.4: show with a different target.
theorem showMismatch(n Nat) n == n {
	show n == 0 // ERROR "not definitionally equal"
}

// §7.4: revert of a name that is not in the context.
theorem revertMissing(n Nat) n == n {
	revert m // ERROR "not in the context"
}

// §7.4: assumption without a matching hypothesis.
theorem noAssumption(hp P) Q {
	assumption // ERROR "no hypothesis"
}
