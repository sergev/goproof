package exercises

import "std/order"

// Max and min, generically and at Nat and Int.
theorem MaxComm(a, b Int) order.Max(a, b) == order.Max(b, a) { exact order.MaxComm(a, b) }

theorem MinLeMax(a, b Nat) order.Min(a, b) <= order.Max(a, b) {
	exact Nat.LeTrans(_, a, _, order.MinLeLeft(a, b), order.LeMaxLeft(a, b))
}

theorem MaxBound(a, b, c Int, h1 a <= c, h2 b <= c) order.Max(a, b) <= c { exact order.MaxLe(a, b, c, h1, h2) }

// Trichotomy, at any linear order.
theorem Trichotomy(a, b Bool) a < b || a == b || b < a { exact order.LtTrichotomy(a, b) }

// A chain of inequalities.
theorem Chain(a, b, c, d Int, h1 a <= b, h2 b < c, h3 c == d) a < d {
	calc {
		a <= b : h1
		_ < c  : h2
		_ == d : h3
	}
}
