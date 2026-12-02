// errorcheck

package p

// §6.9: a decreasing clause whose obligation is false.
func grow(n Nat) Nat decreasing n {
	grow(n + 1) // ERROR "n \+ 1 < n is not proved"
}

// The hypotheses in scope are listed.
func stay(n Nat, h n > 0) Nat decreasing n {
	switch n {
	case Zero:    0
	case Succ(k): stay(k+1, h) // ERROR "k \+ 1 < Nat.Succ\(k\) is not proved from h : 0 < Nat.Succ\(k\)"
	}
}

// Every call passes its parameters unchanged.
func same(n Nat) Nat decreasing n {
	same(n) // ERROR "every call passes its parameters unchanged"
}

// A measure must have a well-founded order.
func f(b Bool) Nat decreasing b { // ERROR "a measure must have a well-founded order: no instance of WellFoundedRelation\[Bool\]"
	f(not(b))
}

// Mutual recursion: every member needs a decreasing clause.
func one(n Nat) Nat decreasing n { two(n) }

func two(n Nat) Nat { one(n) } // ERROR "two needs a decreasing clause"

// The measures of mutually recursive declarations have the same type.
func three(n Nat) Nat decreasing n { four(n, n) }

func four(m, n Nat) Nat decreasing ({m, n}) { three(n) } // ERROR "the same type"

// The explicit proof fails: k < k + 1 does not compute.
func g(n Nat) Nat decreasing n proof { exact Eq.Refl } {
	switch n {
	case Zero:    0
	case Succ(k): g(k) // ERROR "the proof of the decreasing clause fails"
	}
}
