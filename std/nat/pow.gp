package nat

// Powers: a^0 is 1, and a^(n+1) is a^n * a.
@simp
theorem (a Nat) PowZero() a^0 == 1 { rfl }

theorem (a Nat) PowSucc(n Nat) a^(n+1) == a^n * a { rfl }

@simp
theorem (a Nat) PowOne() a^1 == a { exact a.OneMul() }

@simp
theorem OnePow(n Nat) 1^n == 1 {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		rewrite (1).PowSucc(k), ih
	}
}

theorem ZeroPow(n Nat, h 0 < n) 0^n == 0 {
	cases n {
	case Zero:    exfalso; omega
	case Succ(k): rewrite (0).PowSucc(k), (0^k).MulZero()
	}
}

theorem (a Nat) PowAdd(m, n Nat) a^(m+n) == a^m * a^n {
	induction n {
	case Zero: rewrite (a^m).MulOne()
	case Succ(k, ih):
		show a^(m+k) * a == a^m * (a^k*a)
		rewrite ih, (a^m).MulAssoc(a^k, a)
	}
}

theorem (a Nat) PowMul(m, n Nat) a^(m*n) == (a^m)^n {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		show a^(m*k+m) == (a^m)^k * a^m
		rewrite a.PowAdd(m*k, m), ih
	}
}

theorem (a Nat) MulPow(b, n Nat) (a * b)^n == a^n * b^n {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		show (a*b)^k * (a*b) == a^k * a * (b^k*b)
		rewrite ih, (a^k).MulAssoc(b^k, a*b), (a^k).MulAssoc(a, b^k*b)
		rewrite (b^k).MulLeftComm(a, b), a.MulLeftComm(b^k, b)
	}
}

theorem (a Nat) PowPos(n Nat, h 0 < a) 0 < a^n {
	induction n {
	case Zero: decide
	case Succ(k, ih):
		show 0 < a^k * a
		var le 1 * a <= a^k * a = a.MulLeMulRight(1, a^k, ih)
		rewrite a.OneMul() at le
		omega
	}
}

// Powers are monotone in the base, and, from base 1, in the exponent.
theorem (a Nat) PowLePowLeft(b, n Nat, h a <= b) a^n <= b^n {
	induction n {
	case Zero: decide
	case Succ(k, ih):
		show a^k * a <= b^k * b
		var l1 a^k * a <= b^k * a = a.MulLeMulRight(a^k, b^k, ih)
		var l2 b^k * a <= b^k * b = (b^k).MulLeMulLeft(a, b, h)
		omega
	}
}

theorem (a Nat) PowLePowRight(m, n Nat, ha 1 <= a, h m <= n) a^m <= a^n {
	cases m.ExistsOfLe(n, h) {
	case Intro(d, e):
		rewrite <-e, a.PowAdd(m, d)
		var p 1 <= a^d = a.PowPos(d, proof { omega })
		var le (a^m) * 1 <= a^m * a^d = (a^m).MulLeMulLeft(1, a^d, p)
		rewrite (a^m).MulOne() at le
		exact le
	}
}

theorem (a Nat) DvdPow(n Nat, h 0 < n) Dvd(a, a^n) {
	cases n {
	case Zero:    exfalso; omega
	case Succ(k): exact DvdMulLeft(a, a^k)
	}
}
