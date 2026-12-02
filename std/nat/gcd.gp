package nat

// The greatest common divisor, by Euclid's algorithm.
func Gcd(a, b Nat) Nat decreasing b {
	if h := b == 0 { a } else { Gcd(b, a%b) }
}

// The least common multiple.
func Lcm(a, b Nat) Nat { a * b / Gcd(a, b) }

theorem GcdZeroRight(a Nat) Gcd(a, 0) == a {
	unfold Gcd
	rfl
}

theorem GcdRec(a, b Nat, h b != 0) Gcd(a, b) == Gcd(b, a%b) {
	unfold Gcd
	rewrite DiteNeg(_, _, _, h)
}

theorem GcdZeroLeft(b Nat) Gcd(0, b) == b {
	cases NatDecEq[b, 0] {
	case IsTrue(h):  rewrite h, GcdZeroRight(0)
	case IsFalse(h): rewrite GcdRec(0, b, h), b.ZeroMod(), GcdZeroRight(b)
	}
}

// a % b is a minus a multiple of b.
theorem (a Nat) ModEqSub(b Nat) a%b == a - b*(a/b) {
	var e b*(a/b) + a%b == a = a.DivAddMod(b)
	omega
}

// The gcd divides both numbers.
theorem GcdDvd(a, b Nat) Dvd(Gcd(a, b), a) && Dvd(Gcd(a, b), b) decreasing b {
	cases NatDecEq[b, 0] {
	case IsTrue(h):
		rewrite h, GcdZeroRight(a)
		exact And.Mk(DvdRefl(a), DvdZero(a))
	case IsFalse(h):
		rewrite GcdRec(a, b, h)
		cases GcdDvd(b, a%b) {
		case Mk(hb, hm):
			constructor
			var d Dvd(Gcd(b, a%b), b*(a/b)+a%b) = DvdAdd(DvdMul(hb, a/b), hm)
			rewrite a.DivAddMod(b) at d
			exact d
			exact hb
		}
	}
}

theorem GcdDvdLeft(a, b Nat) Dvd(Gcd(a, b), a) { exact GcdDvd(a, b).left }

theorem GcdDvdRight(a, b Nat) Dvd(Gcd(a, b), b) { exact GcdDvd(a, b).right }

// Every common divisor divides the gcd.
theorem DvdGcd[c Nat](a, b Nat, h1 Dvd(c, a), h2 Dvd(c, b)) Dvd(c, Gcd(a, b)) decreasing b {
	cases NatDecEq[b, 0] {
	case IsTrue(h):
		rewrite h, GcdZeroRight(a)
		exact h1
	case IsFalse(h):
		rewrite GcdRec(a, b, h)
		apply DvdGcd(b, a%b, h2)
		rewrite a.ModEqSub(b)
		exact DvdSub(h1, DvdMul(h2, a/b))
	}
}

theorem GcdComm(a, b Nat) Gcd(a, b) == Gcd(b, a) {
	exact DvdAntisymm(DvdGcd(b, a, GcdDvdRight(a, b), GcdDvdLeft(a, b)), DvdGcd(a, b, GcdDvdRight(b, a), GcdDvdLeft(b, a)))
}

theorem GcdSelf(a Nat) Gcd(a, a) == a {
	exact DvdAntisymm(GcdDvdLeft(a, a), DvdGcd(a, a, DvdRefl(a), DvdRefl(a)))
}

theorem GcdOneLeft(a Nat) Gcd(1, a) == 1 { exact DvdOne(GcdDvdLeft(1, a)) }

// The gcd times the lcm is the product.
theorem GcdMulLcm(a, b Nat) Gcd(a, b) * Lcm(a, b) == a * b {
	unfold Lcm
	exact Gcd(a, b).MulDivCancel(DvdMul(GcdDvdLeft(a, b), b))
}

// Remainders scale: (c*a) % (c*b) == c*(a%b).
theorem MulModMul(c, a, b Nat, hc 0 < c, hb 0 < b) (c * a) % (c*b) == c * (a%b) {
	var e b*(a/b) + a%b == a = a.DivAddMod(b)
	var hr a % b < b = a.ModLt(b, hb)
	var h3 c * (a%b+1) <= c * b = c.MulLeMulLeft(a%b+1, b, hr)
	rewrite Nat.LeftDistrib(c, a%b, 1) at h3
	var u c * (a%b) < c * b = proof { omega }
	var v c*a == c*b*(a/b) + c*(a%b) = proof {
		calc {
			c * a == c * (b*(a/b)+a%b) : proof { rewrite e }
			_ == c*b*(a/b) + c*(a%b)   : proof { ring }
		}
	}
	exact (c * a).DivModUnique(c*b, a/b, c*(a%b), v, u).right.Symm()
}

// The gcd scales: Gcd(c*a, c*b) == c * Gcd(a, b).
theorem GcdMulLeft(c, a, b Nat) Gcd(c*a, c*b) == c * Gcd(a, b) decreasing b {
	cases NatDecEq[b, 0] {
	case IsTrue(h):
		rewrite h, c.MulZero(), GcdZeroRight(c * a), GcdZeroRight(a)
	case IsFalse(h):
		cases NatDecEq[c, 0] {
		case IsTrue(hc):
			rewrite hc, a.ZeroMul(), b.ZeroMul(), GcdZeroRight(0), Gcd(a, b).ZeroMul()
		case IsFalse(hc):
			var nz c * b != 0 = proof {
				intro e
				cases c.MulEqZero(b, e) {
				case Inl(x): exact hc(x)
				case Inr(y): exact h(y)
				}
			}
			rewrite GcdRec(c*a, c*b, nz)
			rewrite MulModMul(c, a, b, proof { omega }, proof { omega }), GcdMulLeft(c, b, a%b), GcdRec(a, b, h)
		}
	}
}

// Euclid's lemma: if b is coprime with a and divides a*d, it divides d.
theorem CoprimeDvd[a, b, d Nat](hab Gcd(b, a) == 1, h Dvd(b, a*d)) Dvd(b, d) {
	var g Dvd(b, Gcd(d*b, d*a)) = DvdGcd(
		d*b,
		d*a,
		DvdMulLeft(b, d),
		proof {
			rewrite Nat.MulComm(d, a)
			exact h
		},
	)
	rewrite GcdMulLeft(d, b, a), hab, d.MulOne() at g
	exact g
}

// Divided by their gcd, two numbers, not both zero, are coprime.
theorem GcdDivGcd(a, b Nat, h 0 < Gcd(a, b)) Gcd(a/Gcd(a, b), b/Gcd(a, b)) == 1 {
	var e Gcd(a, b) * Gcd(a/Gcd(a, b), b/Gcd(a, b)) == Gcd(a, b) * 1 = proof {
		rewrite <-GcdMulLeft(Gcd(a, b), a/Gcd(a, b), b/Gcd(a, b))
		rewrite Gcd(a, b).MulDivCancel(GcdDvdLeft(a, b)), Gcd(a, b).MulDivCancel(GcdDvdRight(a, b)), Gcd(a, b).MulOne()
	}
	exact MulLeftCancel(Gcd(a, b), _, 1, h, e)
}

// A positive factor cancels.
theorem MulLeftCancel(n, a, b Nat, hn 0 < n, h n * a == n * b) a == b {
	cases a.LtOrGe(b) {
	case Inl(lt):
		var h1 n * (a+1) <= n * b = n.MulLeMulLeft(a+1, b, lt)
		rewrite Nat.LeftDistrib(n, a, 1) at h1
		omega
	case Inr(ge):
		cases b.LtOrGe(a) {
		case Inl(lt):
			var h1 n * (b+1) <= n * a = n.MulLeMulLeft(b+1, a, lt)
			rewrite Nat.LeftDistrib(n, b, 1) at h1
			omega
		case Inr(ge2): omega
		}
	}
}

// The absolute value of an integer, as a natural number.
func (a Int) NatAbs() Nat {
	switch a {
	case OfNat(n):   n
	case NegSucc(n): n + 1
	}
}

// The gcd of the absolute values of integers.
func IntGcd(a, b Int) Nat { Gcd(a.NatAbs(), b.NatAbs()) }

theorem (a Int) NatAbsNeg() (-a).NatAbs() == a.NatAbs() {
	cases a {
	case OfNat(n):
		cases n {
		case Zero:    rfl
		case Succ(k): rfl
		}
	case NegSucc(n): rfl
	}
}

// |a * k| == |a| * k.
theorem (a Int) NatAbsMulNat(k Nat) (a * Int.OfNat(k)).NatAbs() == a.NatAbs() * k {
	cases a {
	case OfNat(n): rfl
	case NegSucc(n):
		show (-Int.OfNat((n + 1) * k)).NatAbs() == (n+1) * k
		rewrite Int.OfNat((n + 1) * k).NatAbsNeg()
	}
}
