package p

// Tactic blocks (§7).

var [P, Q Prop]

// exact, with proof blocks nested in its term.
theorem Both(hp P, hq Q) P && Q {
	exact And.Mk(proof { exact hp }, proof { exact hq })
}

theorem Nested(hp P) P {
	exact proof {
		exact proof { exact hp }
	}
}

// A proof block as an ordinary term.
func witness(n Nat) Nat { n }

theorem Refl3() witness(3) == 3 { exact proof { exact Eq.Refl } }

// A decreasing clause proved by a tactic block.
func toZero(n Nat) Nat decreasing n proof { exact Eq.Refl } {
	switch n {
	case Zero:    0
	case Succ(k): toZero(0) + 1
	}
}

#check Both
#eval toZero(5)
