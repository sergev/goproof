package stress

func divides(d, n Nat) Bool { decide(n % d == 0) }

// No divisor of n from d up to 1.
func noDivisor(n, d Nat) Bool {
	switch d {
	case Zero:       true
	case Succ(Zero): true
	case Succ(k):    and(not(divides(d, n)), noDivisor(n, k))
	}
}

func prime(n Nat) Bool { and(decide(2 <= n), noDivisor(n, n-1)) }

theorem Prime() prime(1009) == true { decide }

theorem Composite() prime(1007) == false { decide }

// A system of linear constraints.
theorem System(a, b, c, d, e Int, h1 a + b + c + d + e == 15, h2 a - b == 1, h3 b - c == 1, h4 c - d == 1, h5 d - e == 1) a == 5 { omega }

theorem Bounds(x, y, z Nat, h1 3*x + 5*y + 7*z <= 100, h2 x >= 10, h3 y >= 6, h4 z >= 6) False { omega }

theorem Chain(a, b, c, d, e, f, g Nat, h1 a < b, h2 b < c, h3 c < d, h4 d < e, h5 e < f, h6 f < g) a + 6 <= g { omega }
