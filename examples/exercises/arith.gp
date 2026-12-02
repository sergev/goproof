package exercises

import "std/nat"

// Gauss: twice the sum of 0, …, n is n(n + 1).
func sumTo(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): sumTo(k) + (k + 1)
	}
}

theorem Gauss(n Nat) 2 * sumTo(n) == n * (n+1) {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		show 2 * (sumTo(k)+(k+1)) == (k+1) * (k+1+1)
		rewrite (k + 1).MulSucc(k + 1), k.SuccMul(k + 1)
		omega
	}
}

// The sum of the first n odd numbers is n * n.
func sumOdd(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): sumOdd(k) + (2*k + 1)
	}
}

theorem SumOdd(n Nat) sumOdd(n) == n * n {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		show sumOdd(k) + (2*k+1) == (k+1)*(k+1)
		rewrite ih, (k + 1).MulSucc(k), k.SuccMul(k)
		omega
	}
}

// Parity: one of two consecutive numbers is even, so their product is.
theorem EvenOrOdd(n Nat) nat.Dvd(2, n) || nat.Dvd(2, n+1) {
	if h := n % 2 == 0 {
		left; exact n.DvdOfModEqZero(2, h)
	} else {
		right
		exists n/2 + 1
		var e 2*(n/2) + n%2 == n = n.DivAddMod(2)
		omega
	}
}

theorem EvenProduct(n Nat) nat.Dvd(2, n*(n+1)) {
	cases EvenOrOdd(n) {
	case Inl(h): exact nat.DvdMul(h, n+1)
	case Inr(h): rewrite n.MulComm(n + 1); exact nat.DvdMul(h, n)
	}
}

theorem EvenSum(a, b Nat, ha nat.Dvd(2, a), hb nat.Dvd(2, b)) nat.Dvd(2, a+b) { exact nat.DvdAdd(ha, hb) }

// Divisibility.
theorem DvdCancel(a, b, c Nat, h1 nat.Dvd(a, b), h2 nat.Dvd(a, b+c)) nat.Dvd(a, c) { exact nat.DvdAddRight(h1, h2) }

theorem SevenDvd() nat.Dvd(7, 91) && !nat.Dvd(7, 90) { decide }

theorem DvdTransEx(a, b, c Nat, h1 nat.Dvd(a, b), h2 nat.Dvd(b, c)) nat.Dvd(a, c*5) { exact nat.DvdMul(nat.DvdTrans(h1, h2), 5) }

// Consecutive numbers are coprime.
theorem GcdSucc(n Nat) nat.Gcd(n, n+1) == 1 {
	exact nat.DvdOne(nat.DvdAddRight[c: 1](nat.GcdDvdLeft(n, n+1), nat.GcdDvdRight(n, n+1)))
}

theorem GcdValue() nat.Gcd(84, 36) == 12 { rfl }

// The gcd divides every combination.
theorem GcdDvdComb(a, b, x, y Nat) nat.Dvd(nat.Gcd(a, b), a*x+b*y) {
	exact nat.DvdAdd(nat.DvdMul(nat.GcdDvdLeft(a, b), x), nat.DvdMul(nat.GcdDvdRight(a, b), y))
}

// Primes.
theorem Prime101() nat.Prime(101) && !nat.Prime(91) { decide }

theorem PrimeAbove(n Nat) exists(p Nat) p >= n + 1 && nat.Prime(p) { exact nat.ExistsPrimeGe(n + 1) }

theorem PrimeFactor(n Nat, h 2 <= n) exists(p Nat) nat.Prime(p) && nat.Dvd(p, n) { exact nat.ExistsPrimeDvd(n, h) }

// Powers.
theorem PowSum(a, m, n Nat) a^(m+n) * 1 == a^m * a^n { simp; exact a.PowAdd(m, n) }

theorem TwoPow() 2^10 == 1024 { rfl }
