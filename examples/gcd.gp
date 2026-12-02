package examples

import "std/nat"

// Well-founded recursion. The library's Gcd recurses on its second
// argument, which decreases at each call: a % b < b, given b != 0.
theorem GcdZero(a Nat) nat.Gcd(a, 0) == a { exact nat.GcdZeroRight(a) }

theorem GcdDivides(a, b Nat) nat.Dvd(nat.Gcd(a, b), a) && nat.Dvd(nat.Gcd(a, b), b) {
	exact And.Mk(nat.GcdDvdLeft(a, b), nat.GcdDvdRight(a, b))
}

theorem DvdSum(a, b, c Nat, h1 nat.Dvd(a, b), h2 nat.Dvd(a, c)) nat.Dvd(a, b+c) { exact nat.DvdAdd(h1, h2) }

// Divisibility and primality are decidable.
theorem SixDvd() nat.Dvd(6, 42) && !nat.Dvd(5, 42) { decide }

theorem Prime97() nat.Prime(97) { decide }

theorem Infinite(n Nat) exists(p Nat) p >= n && nat.Prime(p) { exact nat.ExistsPrimeGe(n) }

// The obligation n / 2 < n, given h: !(n < 2), proved explicitly.
func log2(n Nat) Nat decreasing n proof { omega } {
	if h := n < 2 { 0 } else { log2(n / 2) + 1 }
}

// A lexicographic measure. It is parenthesized because the measure is a
// header context.
func ack(m, n Nat) Nat decreasing {m, n} {
	switch m, n {
	case Zero, _:          n + 1
	case Succ(i), Zero:    ack(i, 1)
	case Succ(i), Succ(j): ack(i, ack(Succ(i), j))
	}
}

#eval nat.Gcd(12, 18) // 6
#eval nat.Lcm(4, 6)   // 12
#eval log2(1000)      // 9
#eval ack(2, 3)       // 9
#axioms Infinite      // no axioms
