// errorcheck -maxmem=128MiB

package p

// §6.1: a check that exceeds the memory limit fails, and the rest of the
// package is not checked.

func app(xs, ys List[Nat]) List[Nat] {
	switch xs {
	case Nil:         ys
	case Cons(x, xs): Cons(x, app(xs, ys))
	}
}

// dbl(n) has 2^n elements.
func dbl(n Nat) List[Nat] {
	switch n {
	case Zero:    {0}
	case Succ(k): app(dbl(k), dbl(k))
	}
}

func len(xs List[Nat]) Nat {
	switch xs {
	case Nil:         0
	case Cons(_, xs): len(xs) + 1
	}
}

theorem Big() len(dbl(40)) == 0 { decide } // ERROR "memory limit exceeded \(128MiB\)"

// Not checked: no error is reported.
theorem Wrong() 1 == 2 { rfl }
