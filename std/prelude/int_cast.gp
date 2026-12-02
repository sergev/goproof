package prelude

// Natural numbers as integers: Int.OfNat preserves +, *, and the order
// definitionally or by these laws, and - where it does not truncate.

theorem (x Int) AddSubCancelLeft(y Int) x + y - x == y {
	rewrite (x + y).SubEq(x), x.AddComm(y), y.AddAssoc(x, -x), x.AddNeg(), y.AddZero()
}

theorem (x Int) AddSubCancelRight(y Int) x + y - y == x {
	rewrite (x + y).SubEq(y), x.AddAssoc(y, -y), y.AddNeg(), x.AddZero()
}

theorem (a Nat) OfNatNonNeg() 0 <= Int.OfNat(a) { exact NonNeg.Mk(a) }

theorem (a Nat) OfNatLe(b Nat, h a <= b) Int.OfNat(a) <= Int.OfNat(b) {
	cases a.ExistsOfLe(b, h) {
	case Intro(k, e):
		rewrite <-e
		show NonNeg(Int.OfNat(a) + Int.OfNat(k) - Int.OfNat(a))
		rewrite Int.OfNat(a).AddSubCancelLeft(Int.OfNat(k))
		exact NonNeg.Mk(k)
	}
}

theorem (a Nat) OfNatLt(b Nat, h a < b) Int.OfNat(a) < Int.OfNat(b) { exact (a + 1).OfNatLe(b, h) }

theorem (m Nat) OfNatSub(n Nat, h n <= m) Int.OfNat(m - n) == Int.OfNat(m) - Int.OfNat(n) {
	cases n.ExistsOfLe(m, h) {
	case Intro(k, e):
		rewrite <-e, n.AddComm(k), k.AddSub(n)
		exact Int.OfNat(k).AddSubCancelRight(Int.OfNat(n)).Symm()
	}
}

// Truncated subtraction is 0 below.
theorem (m Nat) SubEqZero(n Nat, h m <= n) m - n == 0 {
	cases m.ExistsOfLe(n, h) {
	case Intro(k, e):
		rewrite <-e
		exact m.SubAddRightZero(k)
	}
}

theorem (m Nat) SubAddRightZero(k Nat) m - (m+k) == 0 {
	induction m {
	case Zero:        rewrite k.ZeroAdd(); exact k.ZeroSub()
	case Succ(j, ih): rewrite j.SuccAdd(k), j.SuccSubSucc(j + k); exact ih
	}
}
