package p

// linarith (§7.8): linear arithmetic over a linearly ordered field.

theorem Strict[K LinearOrderedField](x, y K, h1 x < y, h2 2*y <= 3) x < 3/2 { linarith }

theorem Trans[K LinearOrderedField](a, b, c K, h1 a <= b, h2 b <= c) a <= c { linarith }

theorem Antisymm[K LinearOrderedField](a, b K, h1 a <= b, h2 b <= a) a == b { linarith }

// Several hypotheses, scaled.
theorem Scaled[K LinearOrderedField](x, y K, h1 2*x + 3*y <= 7, h2 x - y >= 1, h3 y >= 1) x <= 2 { linarith }

theorem Mean[K LinearOrderedField](x, y K, h x < y) x < (x + y)/2 && (x + y)/2 < y {
	constructor
	linarith
	linarith
}

theorem Contra[K LinearOrderedField](x K, h1 x < 1, h2 x > 2) False { linarith }

// Equalities, and negated comparisons.
theorem Equal[K LinearOrderedField](x, y K, h1 x == 2*y, h2 !(y < 1)) x >= 2 { linarith }

// Extra facts, given as terms.
theorem Given[K LinearOrderedField](x, y K, h x <= y) x - 1 < y { linarith h }

// A numeral argument takes its type from the later arguments.
theorem NumeralFirst[K LinearOrderedField](x K, h1 0 <= x, h2 0 != x) 0 < x { exact LtOfLeNe(0, x, h1, h2) }

theorem NumeralComm[K LinearOrderedField](x K) 0 + x == x + 0 { exact AddComm(0, x) }
