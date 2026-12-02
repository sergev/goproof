// Package nat proves facts about natural numbers beyond the prelude's:
// divisibility, the greatest common divisor, primes, and powers.
package nat

// Multiplication is monotone.
theorem (k Nat) MulLeMulLeft(n, m Nat, h n <= m) k * n <= k * m {
	cases n.ExistsOfLe(m, h) {
	case Intro(d, e):
		rewrite <-e, k.LeftDistrib(n, d)
		exact (k * n).LeAddRight(k * d)
	}
}

theorem (k Nat) MulLeMulRight(n, m Nat, h n <= m) n * k <= m * k {
	rewrite n.MulComm(k), m.MulComm(k)
	exact k.MulLeMulLeft(n, m, h)
}

// Multiplication distributes over truncated subtraction.
theorem (n Nat) MulSub(m, k Nat) n*(m-k) == n*m - n*k {
	cases k.LeTotal(m) {
	case Inl(h):
		cases k.ExistsOfLe(m, h) {
		case Intro(d, e):
			rewrite <-e, n.LeftDistrib(k, d)
			var h1 k + d - k == d = proof { omega }
			var h2 n*k + n*d - n*k == n*d = proof { omega }
			rewrite h1, h2
		}
	case Inr(h):
		var h1 m - k == 0 = proof { omega }
		var h2 n * m <= n * k = n.MulLeMulLeft(m, k, h)
		rewrite h1, n.MulZero()
		omega
	}
}

// The quotient and remainder are unique.
theorem (b Nat) DivModUnique(a, q, r Nat, h1 b == a*q + r, h2 r < a) q == b / a && r == b % a {
	var e a*(b/a) + b%a == b = b.DivAddMod(a)
	var hm b % a < a = b.ModLt(a, proof { omega })
	var hq q == b / a = proof {
		cases q.LtOrGe(b / a) {
		case Inl(lt):
			exfalso
			var k a * (q+1) <= a * (b/a) = a.MulLeMulLeft(q+1, b/a, lt)
			rewrite a.LeftDistrib(q, 1), a.MulOne() at k
			omega
		case Inr(ge):
			cases (b / a).LtOrGe(q) {
			case Inl(gt):
				exfalso
				var k a * (b/a+1) <= a * q = a.MulLeMulLeft(b/a+1, q, gt)
				rewrite a.LeftDistrib(b/a, 1), a.MulOne() at k
				omega
			case Inr(le): omega
			}
		}
	}
	constructor
	exact hq
	rewrite hq at h1
	omega
}

// Divisibility: Dvd(a, b) when a divides b. | is bitwise or, so
// divisibility has no operator (spec §9).
func Dvd(a, b Nat) Prop { exists(k Nat) b == a * k }

theorem DvdIntro(a, k Nat) Dvd(a, a*k) { exact Exists.Intro(k, Eq.Refl) }

theorem DvdRefl(a Nat) Dvd(a, a) { exact Exists.Intro(1, a.MulOne().Symm()) }

theorem DvdZero(a Nat) Dvd(a, 0) { exact Exists.Intro(0, a.MulZero().Symm()) }

theorem OneDvd(a Nat) Dvd(1, a) { exact Exists.Intro(a, a.OneMul().Symm()) }

theorem DvdTrans[a, b, c Nat](h1 Dvd(a, b), h2 Dvd(b, c)) Dvd(a, c) {
	cases h1 {
	case Intro(k, e1):
		cases h2 {
		case Intro(j, e2):
			exists k * j
			rewrite e2, e1, a.MulAssoc(k, j)
		}
	}
}

theorem DvdMulRight(a, b Nat) Dvd(a, a*b) { exact DvdIntro(a, b) }

theorem DvdMulLeft(a, b Nat) Dvd(a, b*a) {
	rewrite b.MulComm(a)
	exact DvdIntro(a, b)
}

theorem DvdMul[a, b Nat](h Dvd(a, b), c Nat) Dvd(a, b*c) { exact DvdTrans(h, DvdMulRight(b, c)) }

theorem DvdAdd[a, b, c Nat](h1 Dvd(a, b), h2 Dvd(a, c)) Dvd(a, b+c) {
	cases h1 {
	case Intro(k, e1):
		cases h2 {
		case Intro(j, e2):
			exists k + j
			rewrite e1, e2, a.LeftDistrib(k, j)
		}
	}
}

theorem DvdSub[a, b, c Nat](h1 Dvd(a, b), h2 Dvd(a, c)) Dvd(a, b-c) {
	cases h1 {
	case Intro(k, e1):
		cases h2 {
		case Intro(j, e2):
			exists k - j
			rewrite e1, e2, a.MulSub(k, j)
		}
	}
}

// a divides c if it divides b and b + c.
theorem DvdAddRight[a, b, c Nat](h1 Dvd(a, b), h2 Dvd(a, b+c)) Dvd(a, c) {
	var e b + c - b == c = proof { omega }
	rewrite <-e
	exact DvdSub(h2, h1)
}

// A positive multiple is at least the divisor.
theorem DvdLe[a, b Nat](h Dvd(a, b), hb 0 < b) a <= b {
	cases h {
	case Intro(k, e):
		cases k {
		case Zero:
			rewrite a.MulZero() at e
			omega
		case Succ(j):
			rewrite e, a.MulSucc(j)
			exact a.LeAddLeft(a * j)
		}
	}
}

theorem DvdAntisymm[a, b Nat](h1 Dvd(a, b), h2 Dvd(b, a)) a == b {
	cases NatDecEq[a, 0] {
	case IsTrue(ha):
		cases h1 {
		case Intro(k, e):
			rewrite ha at e
			rewrite ha, e, k.ZeroMul()
		}
	case IsFalse(ha):
		cases NatDecEq[b, 0] {
		case IsTrue(hb):
			cases h2 {
			case Intro(k, e):
				rewrite hb at e
				rewrite hb, e, k.ZeroMul()
			}
		case IsFalse(hb):
			var l1 a <= b = DvdLe(h1, proof { omega })
			var l2 b <= a = DvdLe(h2, proof { omega })
			omega
		}
	}
}

theorem DvdOne[a Nat](h Dvd(a, 1)) a == 1 { exact DvdAntisymm(h, OneDvd(a)) }

theorem ZeroDvd[a Nat](h Dvd(0, a)) a == 0 {
	cases h {
	case Intro(k, e):
		rewrite e, k.ZeroMul()
	}
}

// Divisibility by the remainder.
theorem (b Nat) ModEqZeroOfDvd[a Nat](h Dvd(a, b)) b % a == 0 {
	cases NatDecEq[a, 0] {
	case IsTrue(ha):
		rewrite ha at h
		rewrite ha, ZeroDvd(h)
	case IsFalse(ha):
		cases h {
		case Intro(k, e):
			exact (b.DivModUnique(a, k, 0, proof { rewrite e }, proof { omega })).right.Symm()
		}
	}
}

theorem (b Nat) DvdOfModEqZero(a Nat, h b % a == 0) Dvd(a, b) {
	exists b / a
	var e a*(b/a) + b%a == b = b.DivAddMod(a)
	rewrite h at e
	omega
}

theorem DvdIffMod(a, b Nat) Dvd(a, b) <-> b % a == 0 {
	constructor
	intro h; exact b.ModEqZeroOfDvd(h)
	intro h; exact b.DvdOfModEqZero(a, h)
}

// a times b / a is b, if a divides b.
theorem (a Nat) MulDivCancel[b Nat](h Dvd(a, b)) a * (b/a) == b {
	var e a*(b/a) + b%a == b = b.DivAddMod(a)
	rewrite b.ModEqZeroOfDvd(h) at e
	omega
}

instance DvdDecidable[a, b Nat] Decidable[Dvd(a, b)] {DecOfIff[d: NatDecEq[b%a, 0]](DvdIffMod(a, b))}
