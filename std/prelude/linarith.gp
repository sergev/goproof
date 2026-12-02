package prelude

// The lemmas with which linarith (spec §7.8) proves its goals, in a
// linearly ordered field. The tactic finds, by Fourier–Motzkin
// elimination, non-negative multiples of its facts, 0 <= e or 0 < e,
// whose sum ring proves to be a constant that contradicts them.

theorem LeOfLt[K LinearOrderedField](a, b K, h a < b) a <= b { exact (LtIffLe(a, b)).mp(h).left }

theorem NeOfLt[K LinearOrderedField](a, b K, h a < b) a != b { exact (LtIffLe(a, b)).mp(h).right }

theorem LtOfLeNe[K LinearOrderedField](a, b K, h1 a <= b, h2 a != b) a < b { exact (LtIffLe(a, b)).mpr(And.Mk(h1, h2)) }

theorem LtIrrefl[K LinearOrderedField](a K, h a < a) False { exact NeOfLt(a, a, h)(Eq.Refl) }

// Facts as signs: a <= b is 0 <= b - a, and so on.
theorem SubNonneg[K LinearOrderedField](a, b K, h a <= b) 0 <= b - a {
	var e a + -a <= b + -a = AddLeAdd(a, b, -a, h)
	rewrite AddNeg(a), <-SubEq(b, a) at e
	exact e
}

theorem SubPos[K LinearOrderedField](a, b K, h a < b) 0 < b - a {
	apply LtOfLeNe(K(0), b-a, SubNonneg(a, b, LeOfLt(a, b, h)))
	intro e
	apply NeOfLt(a, b, h)
	calc {
		a == a + 0     : AddZero(a).Symm()
		_ == a + (b-a) : proof { rewrite e }
		_ == b         : proof { rewrite SubEq(b, a), AddLeftComm(a, b, -a), AddNeg(a), AddZero(b) }
	}
}

theorem EqSubNonneg[K LinearOrderedField](a, b K, h a == b) 0 <= b - a {
	rewrite h, SubEq(b, b), AddNeg(b)
	exact LeRefl(K(0))
}

// The negation of a comparison is a comparison.
theorem LeOfNotLt[K LinearOrderedField](a, b K, h !(a < b)) b <= a {
	cases LeOrLt(b, a) {
	case Inl(x): exact x
	case Inr(y): exact False.Rec[motive: func(_ False) { b <= a }](h(y))
	}
}

theorem LtOfNotLe[K LinearOrderedField](a, b K, h !(a <= b)) b < a {
	cases LeOrLt(a, b) {
	case Inl(x): exact False.Rec[motive: func(_ False) { b < a }](h(x))
	case Inr(y): exact y
	}
}

// Sums and multiples of non-negative and positive elements.
theorem AddNonneg[K LinearOrderedField](a, b K, ha 0 <= a, hb 0 <= b) 0 <= a + b {
	var e1 0 + b <= a + b = AddLeAdd(K(0), a, b, ha)
	rewrite ZeroAdd(b) at e1
	exact LeTrans(K(0), b, a+b, hb, e1)
}

theorem LtLeTrans[K LinearOrderedField](a, b, c K, h1 a < b, h2 b <= c) a < c {
	apply LtOfLeNe(a, c, LeTrans(a, b, c, LeOfLt(a, b, h1), h2))
	intro e
	rewrite <-e at h2
	exact NeOfLt(a, b, h1)(LeAntisymm(a, b, LeOfLt(a, b, h1), h2))
}

theorem AddPosNonneg[K LinearOrderedField](a, b K, ha 0 < a, hb 0 <= b) 0 < a + b {
	var e 0 + a <= b + a = AddLeAdd(K(0), b, a, hb)
	rewrite ZeroAdd(a), AddComm(b, a) at e
	exact LtLeTrans(K(0), a, a+b, ha, e)
}

theorem AddNonnegPos[K LinearOrderedField](a, b K, ha 0 <= a, hb 0 < b) 0 < a + b {
	rewrite AddComm(a, b)
	exact AddPosNonneg(b, a, hb, ha)
}

theorem NumNonneg[K LinearOrderedField](n Nat) K(0) <= OfNat.ofNat(n) {
	induction n {
	case Zero: exact LeRefl(K(0))
	case Succ(k, ih):
		rewrite OfNatSucc[R: K](k)
		exact AddNonneg(K(OfNat.ofNat(k)), 1, ih, LeOfLt(K(0), 1, ZeroLtOne))
	}
}

theorem NumPos[K LinearOrderedField](n Nat) K(0) < OfNat.ofNat(n+1) {
	rewrite OfNatSucc[R: K](n), AddComm(K(OfNat.ofNat(n)), 1)
	exact AddPosNonneg(K(1), OfNat.ofNat(n), ZeroLtOne, NumNonneg(n))
}

theorem MulNonneg[K LinearOrderedField](a, b K, ha 0 <= a, hb 0 <= b) 0 <= a * b {
	cases LeOrLt(a, K(0)) {
	case Inl(x):
		rewrite LeAntisymm(a, K(0), x, ha), ZeroMul(b)
		exact LeRefl(K(0))
	case Inr(pa):
		cases LeOrLt(b, K(0)) {
		case Inl(y):
			rewrite LeAntisymm(b, K(0), y, hb), MulZero(a)
			exact LeRefl(K(0))
		case Inr(pb): exact LeOfLt(K(0), a*b, MulPos(a, b, pa, pb))
		}
	}
}

// k * e for a numeral k.
theorem NumMulNonneg[K LinearOrderedField](n Nat, e K, h 0 <= e) 0 <= K(OfNat.ofNat(n)) * e {
	exact MulNonneg(K(OfNat.ofNat(n)), e, NumNonneg(n), h)
}

theorem NumMulPos[K LinearOrderedField](n Nat, e K, h 0 < e) 0 < K(OfNat.ofNat(n+1)) * e {
	exact MulPos(K(OfNat.ofNat(n+1)), e, NumPos(n), h)
}

// A quotient by a positive numeral: k * (e / k) == e.
theorem NumMulDiv[K LinearOrderedField](n Nat, e K) K(OfNat.ofNat(n+1)) * (e/OfNat.ofNat(n+1)) == e {
	var nz K(OfNat.ofNat(n + 1)) != 0 = func(z K(OfNat.ofNat(n + 1)) == 0) { NeOfLt(K(0), OfNat.ofNat(n+1), NumPos(n))(z.Symm()) }
	rewrite DivEq(e, OfNat.ofNat(n+1)), MulLeftComm(K(OfNat.ofNat(n+1)), e, Inv(OfNat.ofNat(n+1))), MulInv(OfNat.ofNat(n+1), nz)
	exact MulOne(e)
}

// The contradictions: 0 <= c or 0 < c, for c == -k, or 0 < 0.
theorem NotNonnegNeg[K LinearOrderedField](n Nat, h K(0) <= -OfNat.ofNat(n+1)) False {
	var c K(0) < OfNat.ofNat(n+1) = NumPos(n)
	var e K(0) + OfNat.ofNat(n+1) <= -K(OfNat.ofNat(n+1)) + OfNat.ofNat(n+1) = AddLeAdd(K(0), -OfNat.ofNat(n+1), OfNat.ofNat(n+1), h)
	rewrite ZeroAdd(K(OfNat.ofNat(n + 1))), NegAdd(K(OfNat.ofNat(n + 1))) at e
	exact NeOfLt(K(0), OfNat.ofNat(n+1), c)(LeAntisymm(K(0), OfNat.ofNat(n+1), LeOfLt(K(0), OfNat.ofNat(n+1), c), e))
}

theorem NotPosNeg[K LinearOrderedField](n Nat, h K(0) < -OfNat.ofNat(n+1)) False {
	exact NotNonnegNeg(n, LeOfLt(K(0), -OfNat.ofNat(n+1), h))
}

// A sum that is 0 <= s, with s == c, gives 0 <= c.
theorem NonnegOfEq[K LinearOrderedField](s, c K, h 0 <= s, e s == c) 0 <= c {
	rewrite <-e
	exact h
}

theorem PosOfEq[K LinearOrderedField](s, c K, h 0 < s, e s == c) 0 < c {
	rewrite <-e
	exact h
}

// The goals: a comparison follows if its negation is refuted.
theorem LtByContra[K LinearOrderedField](a, b K, h b <= a -> False) a < b {
	cases LeOrLt(b, a) {
	case Inl(x): exact False.Rec[motive: func(_ False) { a < b }](h(x))
	case Inr(y): exact y
	}
}

theorem LeByContra[K LinearOrderedField](a, b K, h b < a -> False) a <= b {
	cases LeOrLt(a, b) {
	case Inl(x): exact x
	case Inr(y): exact False.Rec[motive: func(_ False) { a <= b }](h(y))
	}
}

theorem EqByContra[K LinearOrderedField](a, b K, h1 b < a -> False, h2 a < b -> False) a == b {
	exact LeAntisymm(a, b, LeByContra(a, b, h1), LeByContra(b, a, h2))
}
