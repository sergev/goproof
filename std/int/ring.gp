package int

import "std/nat"

// Addition.
theorem (x Int) AddZero() x.Add(Int.OfNat(0)) == x {
	cases x {
	case OfNat(p):   rfl
	case NegSucc(q): rfl
	}
}

theorem (x Int) AddComm(y Int) x.Add(y) == y.Add(x) {
	rewrite x.addRep(y), y.addRep(x), x.pos().AddComm(y.pos()), x.neg().AddComm(y.neg())
}

theorem (x Int) ZeroAdd() Int.OfNat(0).Add(x) == x {
	rewrite Int.OfNat(0).AddComm(x)
	exact x.AddZero()
}

theorem assocSS(a, b, c, d, e, f Nat) SubNatNat(a, b).Add(SubNatNat(c, d)).Add(SubNatNat(e, f)) == SubNatNat(a, b).Add(SubNatNat(c, d).Add(SubNatNat(e, f))) {
	rewrite addSS(a, b, c, d), addSS(a+c, b+d, e, f), addSS(c, d, e, f), addSS(a, b, c+e, d+f)
	rewrite a.AddAssoc(c, e), b.AddAssoc(d, f)
}

theorem (x Int) AddAssoc(y, z Int) x.Add(y).Add(z) == x.Add(y.Add(z)) {
	rewrite x.rep(), y.rep(), z.rep()
	exact assocSS(x.pos(), x.neg(), y.pos(), y.neg(), z.pos(), z.neg())
}

// Negation.
theorem (x Int) negRep() x.Neg() == SubNatNat(x.neg(), x.pos()) {
	cases x {
	case OfNat(p):
		cases p {
		case Zero:    rfl
		case Succ(k): rfl
		}
	case NegSucc(q): exact Int.OfNat(q + 1).rep()
	}
}

theorem (x Int) NegNeg() x.Neg().Neg() == x {
	cases x {
	case OfNat(p):
		cases p {
		case Zero:    rfl
		case Succ(k): rfl
		}
	case NegSucc(q): rfl
	}
}

theorem subSelf(n Nat) SubNatNat(n, n) == Int.OfNat(0) {
	calc {
		SubNatNat(n, n) == SubNatNat(0+n, 0+n) : proof { rewrite n.ZeroAdd() }
		_ == SubNatNat(0, 0)                   : subAdd(0, 0, n)
	}
}

theorem (x Int) AddNeg() x.Add(x.Neg()) == Int.OfNat(0) {
	cases x {
	case OfNat(p):
		cases p {
		case Zero:    rfl
		case Succ(k): exact subSelf(k + 1)
		}
	case NegSucc(q): exact subSelf(q + 1)
	}
}

theorem (x Int) SubEq(y Int) x.Sub(y) == x.Add(y.Neg()) { rfl }

// Multiplication.
theorem (x Int) MulZero() x.Mul(Int.OfNat(0)) == Int.OfNat(0) {
	cases x {
	case OfNat(p):   rfl
	case NegSucc(q): rfl
	}
}

theorem (x Int) MulOne() x.Mul(Int.OfNat(1)) == x {
	cases x {
	case OfNat(p):
		show Int.OfNat(0 + p) == Int.OfNat(p)
		rewrite p.ZeroAdd()
	case NegSucc(q):
		show NegOfNat(0 + (q + 1)) == Int.NegSucc(q)
		rewrite (q + 1).ZeroAdd()
	}
}

theorem (x Int) MulComm(y Int) x.Mul(y) == y.Mul(x) {
	cases x {
	case OfNat(p):
		cases y {
		case OfNat(r):
			show Int.OfNat(p * r) == Int.OfNat(r*p)
			rewrite p.MulComm(r)
		case NegSucc(q):
			show NegOfNat(p * (q + 1)) == NegOfNat((q + 1)*p)
			rewrite p.MulComm(q + 1)
		}
	case NegSucc(m):
		cases y {
		case OfNat(n):
			show NegOfNat((m + 1) * n) == NegOfNat(n*(m+1))
			rewrite (m + 1).MulComm(n)
		case NegSucc(n):
			show Int.OfNat((m + 1) * (n + 1)) == Int.OfNat((n + 1)*(m+1))
			rewrite (m + 1).MulComm(n + 1)
		}
	}
}

theorem (x Int) OneMul() Int.OfNat(1).Mul(x) == x {
	rewrite Int.OfNat(1).MulComm(x)
	exact x.MulOne()
}

// Products with NegOfNat.
theorem negOfNatMulOfNat(k, n Nat) NegOfNat(k).Mul(Int.OfNat(n)) == NegOfNat(k*n) {
	cases k {
	case Zero:
		show Int.OfNat(0 * n) == NegOfNat(0*n)
		rewrite n.ZeroMul()
	case Succ(j): rfl
	}
}

theorem negOfNatMulNegSucc(k, n Nat) NegOfNat(k).Mul(Int.NegSucc(n)) == Int.OfNat(k*(n+1)) {
	cases k {
	case Zero:
		show NegOfNat(0 * (n + 1)) == Int.OfNat(0*(n+1))
		rewrite (n + 1).ZeroMul()
	case Succ(j): rfl
	}
}

theorem ofNatMulNegOfNat(n, k Nat) Int.OfNat(n).Mul(NegOfNat(k)) == NegOfNat(n*k) {
	cases k {
	case Zero:    rfl
	case Succ(j): rfl
	}
}

theorem negSuccMulNegOfNat(n, k Nat) Int.NegSucc(n).Mul(NegOfNat(k)) == Int.OfNat((n + 1)*k) {
	cases k {
	case Zero:    rfl
	case Succ(j): rfl
	}
}

theorem (x Int) MulAssoc(y, z Int) x.Mul(y).Mul(z) == x.Mul(y.Mul(z)) {
	cases x {
	case OfNat(p):
		cases y {
		case OfNat(q):
			cases z {
			case OfNat(r):
				show Int.OfNat(p * q * r) == Int.OfNat(p*(q*r))
				rewrite p.MulAssoc(q, r)
			case NegSucc(r):
				show NegOfNat(p * q * (r + 1)) == Int.OfNat(p).Mul(NegOfNat(q*(r+1)))
				rewrite ofNatMulNegOfNat(p, q*(r+1)), p.MulAssoc(q, r+1)
			}
		case NegSucc(q):
			cases z {
			case OfNat(r):
				show NegOfNat(p * (q + 1)).Mul(Int.OfNat(r)) == Int.OfNat(p).Mul(NegOfNat((q + 1)*r))
				rewrite negOfNatMulOfNat(p*(q+1), r), ofNatMulNegOfNat(p, (q + 1)*r), p.MulAssoc(q+1, r)
			case NegSucc(r):
				show NegOfNat(p * (q + 1)).Mul(Int.NegSucc(r)) == Int.OfNat(p*((q + 1)*(r+1)))
				rewrite negOfNatMulNegSucc(p*(q+1), r), p.MulAssoc(q+1, r+1)
			}
		}
	case NegSucc(p):
		cases y {
		case OfNat(q):
			cases z {
			case OfNat(r):
				show NegOfNat((p + 1) * q).Mul(Int.OfNat(r)) == NegOfNat((p + 1)*(q*r))
				rewrite negOfNatMulOfNat((p + 1)*q, r), (p + 1).MulAssoc(q, r)
			case NegSucc(r):
				show NegOfNat((p + 1) * q).Mul(Int.NegSucc(r)) == Int.NegSucc(p).Mul(NegOfNat(q*(r+1)))
				rewrite negOfNatMulNegSucc((p + 1)*q, r), negSuccMulNegOfNat(p, q*(r+1)), (p + 1).MulAssoc(q, r+1)
			}
		case NegSucc(q):
			cases z {
			case OfNat(r):
				show Int.OfNat((p + 1) * (q + 1) * r) == Int.NegSucc(p).Mul(NegOfNat((q + 1)*r))
				rewrite negSuccMulNegOfNat(p, (q + 1)*r), (p + 1).MulAssoc(q+1, r)
			case NegSucc(r):
				show NegOfNat((p + 1) * (q + 1) * (r + 1)) == NegOfNat((p + 1)*((q + 1)*(r+1)))
				rewrite (p + 1).MulAssoc(q+1, r+1)
			}
		}
	}
}

// Distributivity, through the pairs: multiplying by a natural number,
// or by a negative one, scales both parts.
theorem (x Int) ofNatMulRep(p Nat) Int.OfNat(p).Mul(x) == SubNatNat(p*x.pos(), p*x.neg()) {
	cases x {
	case OfNat(r):   exact Int.OfNat(p * r).rep()
	case NegSucc(q): exact (p * (q + 1)).negOfNatRep()
	}
}

theorem (k Nat) negOfNatRep() NegOfNat(k) == SubNatNat(0, k) {
	cases k {
	case Zero:    rfl
	case Succ(j): rfl
	}
}

theorem (x Int) negSuccMulRep(q Nat) Int.NegSucc(q).Mul(x) == SubNatNat((q+1)*x.neg(), (q+1)*x.pos()) {
	cases x {
	case OfNat(r):
		show NegOfNat((q + 1) * r) == SubNatNat((q+1)*0, (q+1)*r)
		exact ((q + 1) * r).negOfNatRep()
	case NegSucc(n): exact Int.OfNat((q + 1) * (n + 1)).rep()
	}
}

theorem ofNatMulSS(p, a, b Nat) Int.OfNat(p).Mul(SubNatNat(a, b)) == SubNatNat(p*a, p*b) {
	rewrite SubNatNat(a, b).ofNatMulRep(p)
	apply subEq
	rewrite <-p.LeftDistrib(SubNatNat(a, b).pos(), b), <-p.LeftDistrib(a, SubNatNat(a, b).neg()), posNeg(a, b)
}

theorem negSuccMulSS(q, a, b Nat) Int.NegSucc(q).Mul(SubNatNat(a, b)) == SubNatNat((q+1)*b, (q+1)*a) {
	rewrite SubNatNat(a, b).negSuccMulRep(q)
	apply subEq
	rewrite <-(q + 1).LeftDistrib(SubNatNat(a, b).neg(), a), <-(q + 1).LeftDistrib(b, SubNatNat(a, b).pos())
	rewrite SubNatNat(a, b).neg().AddComm(a), b.AddComm(SubNatNat(a, b).pos()), posNeg(a, b)
}

theorem (x Int) LeftDistrib(y, z Int) x.Mul(y.Add(z)) == x.Mul(y).Add(x.Mul(z)) {
	rewrite y.rep(), z.rep(), addSS(y.pos(), y.neg(), z.pos(), z.neg())
	cases x {
	case OfNat(p):
		rewrite ofNatMulSS(p, y.pos()+z.pos(), y.neg()+z.neg()), ofNatMulSS(p, y.pos(), y.neg()), ofNatMulSS(p, z.pos(), z.neg())
		rewrite addSS(p*y.pos(), p*y.neg(), p*z.pos(), p*z.neg()), p.LeftDistrib(y.pos(), z.pos()), p.LeftDistrib(y.neg(), z.neg())
	case NegSucc(q):
		rewrite negSuccMulSS(q, y.pos()+z.pos(), y.neg()+z.neg()), negSuccMulSS(q, y.pos(), y.neg()), negSuccMulSS(q, z.pos(), z.neg())
		rewrite addSS((q + 1)*y.neg(), (q + 1)*y.pos(), (q + 1)*z.neg(), (q + 1)*z.pos())
		rewrite (q + 1).LeftDistrib(y.neg(), z.neg()), (q + 1).LeftDistrib(y.pos(), z.pos())
	}
}

theorem (x Int) RightDistrib(y, z Int) x.Add(y).Mul(z) == x.Mul(z).Add(y.Mul(z)) {
	rewrite x.Add(y).MulComm(z), z.LeftDistrib(x, y), z.MulComm(x), z.MulComm(y)
}
