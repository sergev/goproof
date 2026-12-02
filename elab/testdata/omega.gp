package p

// omega (§7.8).

// Nat and Int goals.
theorem natLt(a, b Nat, h a < b) a + 1 <= b { omega }

theorem intLt(a, b Int, h a < b) a + 1 <= b { omega }

theorem system(x, y Int, h1 x + y == 5, h2 x - y == 1) x == 3 { omega }

theorem scaled(a, b Nat, h 3*a + 2 <= b*2) a < b { omega }

// Tightening: no integer x has 2x == 1.
theorem parity(x Int, h1 2 * x >= 1, h2 2 * x <= 1) False { omega }

// Truncated subtraction, by cases.
theorem sub(m, n Nat) m - n <= m { omega }

theorem subAdd(m, n Nat, h n <= m) m - n + n == m { omega }

// Division and remainder by literals.
theorem half(n Nat, h !(n < 2)) n / 2 < n { omega }

theorem mod(n Nat) n%3 < 3 && n == 3*(n/3) + n%3 { omega }

// The connectives.
theorem disj(a, b Nat, h a < b || b < a) a != b { omega }

theorem imp(a, b Nat, h a < 5 -> b < 5, ha a == 2) b <= 4 { omega }

theorem notAnd(a Int, h !(a < 0 && a > 0)) a != 0 || a == 0 { omega }

theorem neg(x Int, h !(x <= 3)) x >= 4 { omega }

// Facts refuted without elimination.
theorem closedLt() 1 > 0 { omega }

theorem closedHyp(h 2 < 1) False { omega }

// A destructured existential's proof has a reduced type.
theorem fromExists(h exists(k Nat) 4 == 2 * k) exists(k Nat) 6 == 2 * k {
	k, hk := h
	exists k + 1
	omega
}

// The Omega test (§7.8): equalities solved over the integers, which
// refutes parity contradictions.
theorem ParityEq(a, b Int, h 2*a + 2 == 2*b + 1) False { omega }

theorem ParityMod(n Nat, h n % 2 == 1) (n + 1) % 2 == 0 { omega }

// Pugh's modular step: 3x + 5y == 1 has no solution with 0 <= x, y <= 1.
theorem Modular(x, y Int, h 3*x + 5*y == 1, h1 0 <= x, h2 x <= 1, h3 0 <= y, h4 y <= 1) False { omega }

// Pugh's example: a real solution, no integer one; the dark shadow and
// the grey ones refute it.
theorem DarkGrey(x, y Int, h1 27 <= 11*x + 13*y, h2 11*x + 13*y <= 45, h3 0 <= 7*x - 9*y + 10, h4 7*x - 9*y <= 4) False { omega }

// Only a grey shadow holds the solution: 2 <= 3x <= 3 has x == 1.
theorem Grey(x Int, h1 2 <= 3*x, h2 3*x <= 3) x == 1 { omega }

// A closed term is reduced, not an atom.
theorem ClosedAtom(n Nat, h n < Nat.Pred(1) + 1) n == 0 { omega }
