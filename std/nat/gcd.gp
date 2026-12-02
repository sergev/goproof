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
