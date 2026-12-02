// errorcheck -timeout=1s

package p

// §6.1: a declaration or directive that exceeds the time limit fails,
// and the rest of the package is not checked.

func count(n Nat) Nat {
	switch n {
	case 0:     0
	case k + 1: count(k)
	}
}

theorem Small() count(3) == 0 { rfl }

// The reduction runs long without allocating: only the time limit
// stops it.
#eval count(1000000000) // ERROR "time limit exceeded \(1s\)"

#eval count(5)
