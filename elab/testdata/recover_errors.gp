// errorcheck

package p

// Independent errors in one declaration are all reported.
func two() Nat {
	Nat.Add(
		undefinedA, // ERROR "undefined: undefinedA"
		undefinedB, // ERROR "undefined: undefinedB"
	)
}

// An error term fits where it is used: what it causes is not reported.
func cascade() Nat {
	x := undefinedC // ERROR "undefined: undefinedC"
	Nat.Succ(x)
}

func mixed(f func(Nat) Nat) Nat {
	Nat.Add(
		f(Prop), // ERROR "type mismatch"
		g,       // ERROR "undefined: g"
	)
}

// The signature and the body.
theorem t(h Undefined) 0 == 1 { // ERROR "undefined: Undefined"
	exact Refl
}

// A declaration with errors is not added.
func usesTwo() Nat { two }
