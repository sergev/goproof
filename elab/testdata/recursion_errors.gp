// errorcheck

package p

// §6.9: recursion that never decreases.
func loop(n Nat) Nat {
	loop(n) // ERROR "cannot prove termination of loop: this call passes n unchanged"
}

// A recursive call on a larger value.
func up(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): up(Succ(Succ(k))) // ERROR "in this call, Nat.Succ\(Nat.Succ\(k\)\) is not structurally smaller than n \(tried n\)"
	}
}

// A call on a value computed from a smaller one.
func half(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): half(k - 1) // ERROR "k - 1 is not structurally smaller"
	}
}

// No parameter to recurse on.
func f(b Bool) Nat {
	f(not(b)) // ERROR "termination of f: no parameter is of an inductive type|termination"
}

// A theorem may not prove itself.
theorem Circular(n Nat) n == n {
	exact Circular(n) // ERROR "termination"
}

// The function is used without arguments.
func g(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): apply(g, k) // ERROR "used here without its arguments"
	}
}

func apply(h func(n Nat) Nat, n Nat) Nat { h(n) }

// Mutual recursion that does not decrease.
func ping(n Nat) Nat { pong(n) } // ERROR "termination"

func pong(n Nat) Nat { ping(n) }

// Members of a recursive group share their universe levels.
func lenA[u Level, A Type(u)](xs List[A]) Nat {
	lenB(xs)
}

func lenB[v Level, B Type(v)](xs List[B]) Nat { lenA(xs) } // ERROR "same universe levels"
