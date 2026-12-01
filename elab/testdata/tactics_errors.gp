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
