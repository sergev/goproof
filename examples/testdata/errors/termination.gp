// errorcheck

package p

// §6.9: recursion that never decreases.
func loop(n Nat) Nat {
	loop(n) // ERROR "termination"
}

// §6.9: a recursive call on a larger value.
func up(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): up(Succ(Succ(k))) // ERROR "termination"
	}
}

// §6.9: a decreasing clause whose obligation is false.
func grow(n Nat) Nat decreasing n {
	grow(n + 1) // ERROR "n \+ 1 < n"
}

// §6.9: a theorem may not prove itself.
theorem circular(n Nat) n == n {
	exact circular(n) // ERROR "termination"
}

// §6.2: a recursive group may not contain an axiom.
axiom Ax(n Nat) f(n) == n // ERROR "invalid recursion through axiom Ax"

func f(n Nat) Nat {
	g(n, Ax(n))
}

func g(n Nat, h f(n) == n) Nat { n }

// §6.9: mutual measures must have the same type.
func even(n Nat) Bool decreasing n {
	switch n {
	case Zero:    true
	case Succ(k): odd(k, k)
	}
}

func odd(m, n Nat) Bool decreasing ({m, n}) { // ERROR "the same type"
	switch n {
	case Zero:    false
	case Succ(k): even(k)
	}
}
