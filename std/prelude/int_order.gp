package prelude

// Negation of sums, from the uniqueness of inverses.
theorem negUnique(x, y Int, h x + y == 0) y == -x {
	calc {
		y == 0 + y      : y.ZeroAdd().Symm()
		_ == -x + x + y : proof { rewrite (-x).AddComm(x), x.AddNeg() }
		_ == -x + (x+y) : (-x).AddAssoc(x, y)
		_ == -x + 0     : proof { rewrite h }
		_ == -x         : (-x).AddZero()
	}
}

theorem (x Int) addNegAdd(y Int) x + y + (-x + -y) == 0 {
	rewrite x.AddAssoc(y, -x + -y), <-y.AddAssoc(-x, -y), y.AddComm(-x), (-x).AddAssoc(y, -y), y.AddNeg(), (-x).AddZero(), x.AddNeg()
}

theorem (x Int) NegAdd(y Int) -(x + y) == -x + -y {
	exact negUnique(x+y, -x + -y, x.addNegAdd(y)).Symm()
}

theorem (c Int) SubAddSub(b, a Int) c - b + (b-a) == c - a {
	rewrite c.SubEq(b), b.SubEq(a), c.SubEq(a)
	rewrite <-(c + -b).AddAssoc(b, -a), c.AddAssoc(-b, b), (-b).AddComm(b), b.AddNeg(), c.AddZero()
}

theorem (b Int) AddSubAdd(a, k Int) b + k - (a+k) == b - a {
	rewrite (b + k).SubEq(a + k), b.SubEq(a), a.NegAdd(k)
	rewrite b.AddAssoc(k, -a + -k), <-k.AddAssoc(-a, -k), k.AddComm(-a), (-a).AddAssoc(k, -k), k.AddNeg(), (-a).AddZero()
}

// The order (§5.7): a <= b is NonNeg(b - a), and a < b is a + 1 <= b.
theorem nonNegAdd(x, y Int, hx NonNeg(x), hy NonNeg(y)) NonNeg(x + y) {
	cases hx {
	case Mk(m):
		cases hy {
		case Mk(n): exact NonNeg.Mk(m + n)
		}
	}
}

theorem (a Int) LeRefl() a <= a {
	show NonNeg(a - a)
	rewrite a.SubEq(a), a.AddNeg()
	exact NonNeg.Mk(0)
}

theorem (a Int) LeTrans(b, c Int, h1 a <= b, h2 b <= c) a <= c {
	show NonNeg(c - a)
	rewrite <-c.SubAddSub(b, a)
	exact nonNegAdd(c-b, b-a, h2, h1)
}

theorem (a Int) AddLeAdd(b, k Int, h a <= b) a + k <= b + k {
	show NonNeg(b + k - (a + k))
	rewrite b.AddSubAdd(a, k)
	exact h
}

theorem (a Int) LtLeTrans(b, c Int, h1 a < b, h2 b <= c) a < c {
	exact (a + 1).LeTrans(b, c, h1, h2)
}

theorem (a Int) LeLtTrans(b, c Int, h1 a <= b, h2 b < c) a < c {
	exact (a + 1).LeTrans(b+1, c, a.AddLeAdd(b, 1, h1), h2)
}

theorem (a Int) LeAddOne() a <= a + 1 {
	calc {
		a == 0 + a : a.ZeroAdd().Symm()
		_ <= 1 + a : Int.OfNat(0).AddLeAdd(1, a, NonNeg.Mk(1))
		_ == a + 1 : Int.OfNat(1).AddComm(a)
	}
}

theorem (a Int) LeOfLt(b Int, h a < b) a <= b {
	exact a.LeTrans(a+1, b, a.LeAddOne(), h)
}

theorem (a Int) LtTrans(b, c Int, h1 a < b, h2 b < c) a < c {
	exact a.LtLeTrans(b, c, h1, b.LeOfLt(c, h2))
}

theorem (a Int) LtAddOne() a < a + 1 { exact (a + 1).LeRefl() }

theorem (a Int) LtAddOneOfLe(b Int, h a <= b) a < b + 1 {
	calc {
		a <= b    : h
		_ < b + 1 : b.LtAddOne()
	}
}

theorem (a Int) LtOfLtLe(b, c, d Int, h1 a < b, h2 b <= c, h3 c == d) a < d {
	calc {
		a < b  : h1
		_ <= c : h2
		_ == d : h3
	}
}

// calc chains the order (§7.6).
instance IntLeLe Trans[Int, func(a, b Int) { a <= b }, func(a, b Int) { a <= b }, func(a, b Int) { a <= b }] {
	trans: func(a, b, c Int, h1 a <= b, h2 b <= c) { a.LeTrans(b, c, h1, h2) },
}

instance IntLtLe Trans[Int, func(a, b Int) { a < b }, func(a, b Int) { a <= b }, func(a, b Int) { a < b }] {
	trans: func(a, b, c Int, h1 a < b, h2 b <= c) { a.LtLeTrans(b, c, h1, h2) },
}

instance IntLeLt Trans[Int, func(a, b Int) { a <= b }, func(a, b Int) { a < b }, func(a, b Int) { a < b }] {
	trans: func(a, b, c Int, h1 a <= b, h2 b < c) { a.LeLtTrans(b, c, h1, h2) },
}

instance IntLtLt Trans[Int, func(a, b Int) { a < b }, func(a, b Int) { a < b }, func(a, b Int) { a < b }] {
	trans: func(a, b, c Int, h1 a < b, h2 b < c) { a.LtTrans(b, c, h1, h2) },
}
