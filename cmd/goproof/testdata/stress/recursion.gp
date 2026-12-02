// Package stress is a benchmark of checking: deep recursion, large
// decide and omega goals, and long simp chains (cmd/goproof/bench_test.go).
package stress

// Structural recursion, unary, with the kernel's literal arithmetic.
func sum(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): sum(k) + n
	}
}

theorem SumBig() sum(3000) == 4501500 { rfl }

// Two recursive calls: BRecOn shares the values below.
func fib(n Nat) Nat {
	switch n {
	case Zero:          0
	case Succ(Zero):    1
	case Succ(Succ(k)): fib(k) + fib(k+1)
	}
}

theorem FibBig() fib(300) == 222232244629420445529739893461909967206666939096499764990979600 { rfl }

// Well-founded recursion on a lexicographic measure.
func ack(m, n Nat) Nat decreasing {m, n} {
	switch m, n {
	case Zero, _:          n + 1
	case Succ(i), Zero:    ack(i, 1)
	case Succ(i), Succ(j): ack(i, ack(Succ(i), j))
	}
}

theorem AckBig() ack(3, 3) == 61 { rfl }

// Well-founded recursion on a measure, with large literals.
func gcd(a, b Nat) Nat decreasing b {
	if h := b == 0 { a } else { gcd(b, a%b) }
}

theorem GcdBig() gcd(832040, 514229) == 1 { rfl }
