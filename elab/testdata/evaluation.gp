package evaluation

// Evaluation in bounded time: the kernel caches the values that BRecOn
// shares, and well-founded recursion unfolds WfGen's lazy accessibility
// proofs, not the measure's own.

func Fib(n Nat) Nat {
	switch n {
	case 0:     1
	case 1:     1
	case n + 2: Fib(n + 1) + Fib(n)
	}
}

#reduce Fib(60)

func Append(xs, ys List[Nat]) List[Nat] {
	switch xs {
	case Nil:        ys
	case Cons(a, t): Cons(a, Append(t, ys))
	}
}

func NatToBin(n Nat) List[Nat] decreasing n {
	switch n {
	case 0:     {0}
	case 1:     {1}
	case n + 2: Append(NatToBin((n + 2)/2), {n % 2})
	}
}

#eval NatToBin(1234567)

func Ack(x, y Nat) Nat decreasing {x, y} {
	switch x, y {
	case 0, y:         y + 1
	case x + 1, 0:     Ack(x, 1)
	case x + 1, y + 1: Ack(x, Ack(x+1, y))
	}
}

#eval Ack(3, 3)
