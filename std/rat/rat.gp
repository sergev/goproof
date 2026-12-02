// Package rat declares the rational numbers, as reduced fractions, their
// arithmetic and order, and their laws: Rat is a Field and a
// LinearOrderedField of the prelude, so that ring and linarith work on it
// (spec §9).
package rat

import "std/nat"

// Integers, as the fractions need them.

// An integer divided by a natural number, rounding towards zero; exact
// where the number divides it.
func (a Int) DivNat(g Nat) Int {
	switch a {
	case OfNat(n):   Int.OfNat(n / g)
	case NegSucc(n): -Int.OfNat((n + 1) / g)
	}
}

theorem (a Int) MulDivNat(g Nat, h nat.Dvd(g, a.NatAbs())) Int.OfNat(g) * a.DivNat(g) == a {
	cases a {
	case OfNat(n):
		show Int.OfNat(g * (n / g)) == Int.OfNat(n)
		rewrite g.MulDivCancel(h)
	case NegSucc(n):
		show Int.OfNat(g) * -Int.OfNat((n+1)/g) == Int.NegSucc(n)
		rewrite MulNeg(Int.OfNat(g), Int.OfNat((n + 1)/g))
		show -Int.OfNat(g * ((n + 1) / g)) == Int.NegSucc(n)
		rewrite g.MulDivCancel(h)
	}
}

theorem (a Int) NatAbsDivNat(g Nat) a.DivNat(g).NatAbs() == a.NatAbs() / g {
	cases a {
	case OfNat(n): rfl
	case NegSucc(n):
		show (-Int.OfNat((n + 1) / g)).NatAbs() == (n+1) / g
		rewrite Int.OfNat((n + 1) / g).NatAbsNeg()
	}
}

// Integers have no zero divisors.
theorem IntMulEqZero(a, b Int, h a * b == 0) a == 0 || b == 0 {
	cases a {
	case OfNat(m):
		cases b {
		case OfNat(n):
			cases m.MulEqZero(n, OfNatInj(m*n, 0, h)) {
			case Inl(x): exact Or.Inl(proof { rewrite x })
			case Inr(y): exact Or.Inr(proof { rewrite y })
			}
		case NegSucc(n):
			var e0 -Int.OfNat(m * (n + 1)) == 0 = h
			var e (-Int.OfNat(m * (n + 1))).NatAbs() == Int.OfNat(0).NatAbs() = CongrArg(func(z Int) { z.NatAbs() }, e0)
			rewrite Int.OfNat(m * (n + 1)).NatAbsNeg() at e
			cases m.MulEqZero(n+1, e) {
			case Inl(x): exact Or.Inl(proof { rewrite x })
			case Inr(y): cases y
			}
		}
	case NegSucc(m):
		cases b {
		case OfNat(n):
			var e0 -Int.OfNat((m + 1) * n) == 0 = h
			var e (-Int.OfNat((m + 1) * n)).NatAbs() == Int.OfNat(0).NatAbs() = CongrArg(func(z Int) { z.NatAbs() }, e0)
			rewrite Int.OfNat((m + 1) * n).NatAbsNeg() at e
			cases (m + 1).MulEqZero(n, e) {
			case Inl(x): cases x
			case Inr(y): exact Or.Inr(proof { rewrite y })
			}
		case NegSucc(n):
			var e Int.OfNat((m + 1) * (n + 1)) == 0 = h
			cases (m + 1).MulEqZero(n+1, OfNatInj(_, 0, e)) {
			case Inl(x): cases x
			case Inr(y): cases y
			}
		}
	}
}

theorem NatMulPos(a, b Nat, ha 0 < a, hb 0 < b) 0 < a * b {
	cases NatDecEq[a*b, 0] {
	case IsTrue(h):
		cases a.MulEqZero(b, h) {
		case Inl(x): omega
		case Inr(y): omega
		}
	case IsFalse(h): omega
	}
}

// A positive factor cancels.
theorem IntMulRightCancel(a, b Int, k Nat, hk 0 < k, h a * Int.OfNat(k) == b * Int.OfNat(k)) a == b {
	var z (a - b) * Int.OfNat(k) == 0 = proof {
		var e (a - b)*Int.OfNat(k) == a*Int.OfNat(k) - b*Int.OfNat(k) = proof { ring }
		rewrite e, h
		ring
	}
	cases IntMulEqZero(a-b, Int.OfNat(k), z) {
	case Inl(e): omega
	case Inr(e):
		var k0 k == 0 = OfNatInj(k, 0, e)
		omega
	}
}

// A rational number: a fraction in lowest terms, with a positive
// denominator, so that equal rationals are equal structures.
type Rat struct {
	Num     Int
	Den     Nat
	DenPos  0 < Den
	Reduced nat.Gcd(Num.NatAbs(), Den) == 1
}

theorem GcdPos(n Int, d Nat, hd 0 < d) 0 < nat.Gcd(n.NatAbs(), d) {
	cases NatDecEq[nat.Gcd(n.NatAbs(), d), 0] {
	case IsTrue(h):
		var z nat.Dvd(nat.Gcd(n.NatAbs(), d), d) = nat.GcdDvdRight(n.NatAbs(), d)
		rewrite h at z
		var e d == 0 = nat.ZeroDvd(z)
		omega
	case IsFalse(h): omega
	}
}

theorem DenPosOf(n Int, d Nat, hd 0 < d) 0 < d / nat.Gcd(n.NatAbs(), d) {
	var e nat.Gcd(n.NatAbs(), d) * (d/nat.Gcd(n.NatAbs(), d)) == d = nat.Gcd(n.NatAbs(), d).MulDivCancel(nat.GcdDvdRight(n.NatAbs(), d))
	cases NatDecEq[d/nat.Gcd(n.NatAbs(), d), 0] {
	case IsTrue(h):
		rewrite h, nat.Gcd(n.NatAbs(), d).MulZero() at e
		omega
	case IsFalse(h): omega
	}
}

theorem ReducedOf(n Int, d Nat, hd 0 < d) nat.Gcd(n.DivNat(nat.Gcd(n.NatAbs(), d)).NatAbs(), d/nat.Gcd(n.NatAbs(), d)) == 1 {
	rewrite n.NatAbsDivNat(nat.Gcd(n.NatAbs(), d))
	exact nat.GcdDivGcd(n.NatAbs(), d, GcdPos(n, d, hd))
}

// MkRat(n, d) is the fraction n/d, divided by the gcd.
func MkRat(n Int, d Nat, hd 0 < d) Rat {
	Rat{n.DivNat(nat.Gcd(n.NatAbs(), d)), d / nat.Gcd(n.NatAbs(), d), DenPosOf(n, d, hd), ReducedOf(n, d, hd)}
}

// MkRat(n, d) represents n/d.
theorem MkRatCross(n Int, d Nat, hd 0 < d) MkRat(n, d, hd).Num * Int.OfNat(d) == n * Int.OfNat(MkRat(n, d, hd).Den) {
	var hn Int.OfNat(nat.Gcd(n.NatAbs(), d)) * n.DivNat(nat.Gcd(n.NatAbs(), d)) == n = n.MulDivNat(nat.Gcd(n.NatAbs(), d), nat.GcdDvdLeft(n.NatAbs(), d))
	var hdd nat.Gcd(n.NatAbs(), d) * (d/nat.Gcd(n.NatAbs(), d)) == d = nat.Gcd(n.NatAbs(), d).MulDivCancel(nat.GcdDvdRight(n.NatAbs(), d))
	calc {
		MkRat(n, d, hd).Num * Int.OfNat(d) == n.DivNat(nat.Gcd(n.NatAbs(), d)) * Int.OfNat(nat.Gcd(n.NatAbs(), d)*(d/nat.Gcd(n.NatAbs(), d))) : proof { rewrite hdd }
		_ == n.DivNat(nat.Gcd(n.NatAbs(), d)) * (Int.OfNat(nat.Gcd(n.NatAbs(), d))*Int.OfNat(d/nat.Gcd(n.NatAbs(), d)))                       : Eq.Refl
		_ == Int.OfNat(nat.Gcd(n.NatAbs(), d)) * n.DivNat(nat.Gcd(n.NatAbs(), d)) * Int.OfNat(d/nat.Gcd(n.NatAbs(), d))                       : proof { ring }
		_ == n * Int.OfNat(MkRat(n, d, hd).Den)                                                                                               : proof { rewrite hn }
	}
}

// Rationals are equal if their cross products are.
theorem Ext(x, y Rat, h x.Num * Int.OfNat(y.Den) == y.Num * Int.OfNat(x.Den)) x == y {
	cases x {
	case Mk(xn, xd, xp, xr):
		cases y {
		case Mk(yn, yd, yp, yr):
			var a (xn * Int.OfNat(yd)).NatAbs() == (yn * Int.OfNat(xd)).NatAbs() = CongrArg(func(z Int) { z.NatAbs() }, h)
			rewrite xn.NatAbsMulNat(yd), yn.NatAbsMulNat(xd) at a
			var d1 nat.Dvd(xd, yd) = nat.CoprimeDvd(
				proof {
					rewrite nat.GcdComm(xd, xn.NatAbs())
					exact xr
				},
				proof {
					rewrite a, Nat.MulComm(yn.NatAbs(), xd)
					exact nat.DvdMulRight(xd, yn.NatAbs())
				},
			)
			var d2 nat.Dvd(yd, xd) = nat.CoprimeDvd(
				proof {
					rewrite nat.GcdComm(yd, yn.NatAbs())
					exact yr
				},
				proof {
					rewrite <-a, Nat.MulComm(xn.NatAbs(), yd)
					exact nat.DvdMulRight(yd, xn.NatAbs())
				},
			)
			var hd xd == yd = nat.DvdAntisymm(d1, d2)
			subst hd
			var hn xn == yn = IntMulRightCancel(xn, yn, xd, xp, h)
			subst hn
			rfl
		}
	}
}

// MkRat respects equal ratios.
theorem MkRatEq(n1 Int, d1 Nat, h1 0 < d1, n2 Int, d2 Nat, h2 0 < d2, h n1 * Int.OfNat(d2) == n2 * Int.OfNat(d1)) MkRat(n1, d1, h1) == MkRat(n2, d2, h2) {
	apply Ext
	apply IntMulRightCancel(_, _, d1*d2, NatMulPos(d1, d2, h1, h2))
	calc {
		MkRat(n1, d1, h1).Num * Int.OfNat(MkRat(n2, d2, h2).Den) * Int.OfNat(d1*d2) == MkRat(n1, d1, h1).Num * Int.OfNat(d1) * (Int.OfNat(MkRat(n2, d2, h2).Den)*Int.OfNat(d2)) : proof {
			show MkRat(n1, d1, h1).Num * Int.OfNat(MkRat(n2, d2, h2).Den) * (Int.OfNat(d1)*Int.OfNat(d2)) == MkRat(n1, d1, h1).Num * Int.OfNat(d1) * (Int.OfNat(MkRat(n2, d2, h2).Den)*Int.OfNat(d2))
			ring
		}
		_ == n1 * Int.OfNat(MkRat(n1, d1, h1).Den) * (Int.OfNat(MkRat(n2, d2, h2).Den)*Int.OfNat(d2)) : proof { rewrite MkRatCross(n1, d1, h1) }
		_ == n1 * Int.OfNat(d2) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(MkRat(n2, d2, h2).Den)) : proof { ring }
		_ == n2 * Int.OfNat(d1) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(MkRat(n2, d2, h2).Den)) : proof { rewrite h }
		_ == MkRat(n2, d2, h2).Num * Int.OfNat(d2) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(d1)) : proof {
			rewrite MkRatCross(n2, d2, h2)
			ring
		}
		_ == MkRat(n2, d2, h2).Num * Int.OfNat(MkRat(n1, d1, h1).Den) * Int.OfNat(d1*d2) : proof {
			show MkRat(n2, d2, h2).Num * Int.OfNat(d2) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(d1)) == MkRat(n2, d2, h2).Num * Int.OfNat(MkRat(n1, d1, h1).Den) * (Int.OfNat(d1)*Int.OfNat(d2))
			ring
		}
	}
}

// Arithmetic.

func (x Rat) Add(y Rat) Rat {
	MkRat(x.Num*Int.OfNat(y.Den)+y.Num*Int.OfNat(x.Den), x.Den*y.Den, NatMulPos(x.Den, y.Den, x.DenPos, y.DenPos))
}

func (x Rat) Mul(y Rat) Rat {
	MkRat(x.Num*y.Num, x.Den*y.Den, NatMulPos(x.Den, y.Den, x.DenPos, y.DenPos))
}

func (x Rat) Neg() Rat { MkRat(-x.Num, x.Den, x.DenPos) }

func (x Rat) Sub(y Rat) Rat { x.Add(y.Neg()) }

// The natural number n as a rational.
func OfNatRat(n Nat) Rat {
	Rat{
		Int.OfNat(n),
		1,
		OnePos,
		proof {
			show nat.Gcd(n, 1) == 1
			rewrite nat.GcdComm(n, 1)
			exact nat.GcdOneLeft(n)
		},
	}
}

func (x Rat) Pow(n Nat) Rat {
	switch n {
	case Zero:    OfNatRat(1)
	case Succ(k): x.Pow(k).Mul(x)
	}
}

instance RatAdd Add[Rat] {add: Rat.Add}

instance RatMul Mul[Rat] {mul: Rat.Mul}

instance RatNeg Neg[Rat] {neg: Rat.Neg}

instance RatSub Sub[Rat] {sub: Rat.Sub}

instance RatOfNat OfNat[Rat] {ofNat: OfNatRat}

instance RatPow Pow[Rat] {pow: Rat.Pow}

// Every rational is the fraction of its numerator and denominator.
theorem (x Rat) Repr() x == MkRat(x.Num, x.Den, x.DenPos) {
	exact Ext(x, MkRat(x.Num, x.Den, x.DenPos), MkRatCross(x.Num, x.Den, x.DenPos).Symm())
}

theorem CastMul(a, b Nat) Int.OfNat(a * b) == Int.OfNat(a) * Int.OfNat(b) { rfl }

theorem AddMk(n1 Int, d1 Nat, h1 0 < d1, n2 Int, d2 Nat, h2 0 < d2) MkRat(n1, d1, h1) + MkRat(n2, d2, h2) == MkRat(n1*Int.OfNat(d2)+n2*Int.OfNat(d1), d1*d2, NatMulPos(d1, d2, h1, h2)) {
	apply MkRatEq
	var c1 MkRat(n1, d1, h1).Num * Int.OfNat(d1) == n1 * Int.OfNat(MkRat(n1, d1, h1).Den) = MkRatCross(n1, d1, h1)
	var c2 MkRat(n2, d2, h2).Num * Int.OfNat(d2) == n2 * Int.OfNat(MkRat(n2, d2, h2).Den) = MkRatCross(n2, d2, h2)
	simp only CastMul
	calc {
		(MkRat(n1, d1, h1).Num*Int.OfNat(MkRat(n2, d2, h2).Den) + MkRat(n2, d2, h2).Num*Int.OfNat(MkRat(n1, d1, h1).Den))*(Int.OfNat(d1)*Int.OfNat(d2)) == MkRat(n1, d1, h1).Num*Int.OfNat(d1)*(Int.OfNat(MkRat(n2, d2, h2).Den)*Int.OfNat(d2)) + MkRat(n2, d2, h2).Num*Int.OfNat(d2)*(Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(d1)) : proof { ring }
		_ == n1*Int.OfNat(MkRat(n1, d1, h1).Den)*(Int.OfNat(MkRat(n2, d2, h2).Den)*Int.OfNat(d2)) + n2*Int.OfNat(MkRat(n2, d2, h2).Den)*(Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(d1))                                                                                                                                               : proof { rewrite c1, c2 }
		_ == (n1*Int.OfNat(d2)+n2*Int.OfNat(d1)) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(MkRat(n2, d2, h2).Den))                                                                                                                                                                                                                 : proof { ring }
	}
}

theorem MulMk(n1 Int, d1 Nat, h1 0 < d1, n2 Int, d2 Nat, h2 0 < d2) MkRat(n1, d1, h1) * MkRat(n2, d2, h2) == MkRat(n1*n2, d1*d2, NatMulPos(d1, d2, h1, h2)) {
	apply MkRatEq
	var c1 MkRat(n1, d1, h1).Num * Int.OfNat(d1) == n1 * Int.OfNat(MkRat(n1, d1, h1).Den) = MkRatCross(n1, d1, h1)
	var c2 MkRat(n2, d2, h2).Num * Int.OfNat(d2) == n2 * Int.OfNat(MkRat(n2, d2, h2).Den) = MkRatCross(n2, d2, h2)
	simp only CastMul
	calc {
		MkRat(n1, d1, h1).Num * MkRat(n2, d2, h2).Num * (Int.OfNat(d1)*Int.OfNat(d2)) == MkRat(n1, d1, h1).Num * Int.OfNat(d1) * (MkRat(n2, d2, h2).Num*Int.OfNat(d2)) : proof { ring }
		_ == n1 * Int.OfNat(MkRat(n1, d1, h1).Den) * (n2*Int.OfNat(MkRat(n2, d2, h2).Den))                                                                             : proof { rewrite c1, c2 }
		_ == n1 * n2 * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(MkRat(n2, d2, h2).Den))                                                                             : proof { ring }
	}
}

theorem NegMk(n Int, d Nat, h 0 < d) -MkRat(n, d, h) == MkRat(-n, d, h) {
	apply MkRatEq
	var c MkRat(n, d, h).Num * Int.OfNat(d) == n * Int.OfNat(MkRat(n, d, h).Den) = MkRatCross(n, d, h)
	calc {
		-MkRat(n, d, h).Num * Int.OfNat(d) == -(MkRat(n, d, h).Num * Int.OfNat(d)) : proof { ring }
		_ == -(n * Int.OfNat(MkRat(n, d, h).Den))                                  : proof { rewrite c }
		_ == -n * Int.OfNat(MkRat(n, d, h).Den)                                    : proof { ring }
	}
}

theorem OnePos() Nat(0) < 1 { decide }

theorem OfNatMk(n Nat) Rat(OfNat.ofNat(n)) == MkRat(Int.OfNat(n), 1, OnePos) {
	exact OfNatRat(n).Repr()
}

// The laws of a commutative ring: each becomes an equation of integers,
// which ring proves.
theorem (x Rat) AddComm(y Rat) x + y == y + x {
	apply MkRatEq
	simp only CastMul
	ring
}

theorem (x Rat) AddAssoc(y, z Rat) x + y + z == x + (y+z) {
	rewrite x.Repr(), y.Repr(), z.Repr()
	simp only AddMk
	apply MkRatEq
	simp only CastMul
	ring
}

theorem (x Rat) ZeroAdd() 0 + x == x {
	rewrite OfNatMk(0), x.Repr()
	simp only AddMk
	apply MkRatEq
	simp only CastMul
}

theorem (x Rat) MulComm(y Rat) x * y == y * x {
	apply MkRatEq
	simp only CastMul
	ring
}

theorem (x Rat) MulAssoc(y, z Rat) x * y * z == x * (y*z) {
	rewrite x.Repr(), y.Repr(), z.Repr()
	simp only MulMk
	apply MkRatEq
	simp only CastMul
	ring
}

theorem (x Rat) OneMul() 1 * x == x {
	rewrite OfNatMk(1), x.Repr()
	simp only MulMk
	apply MkRatEq
	simp only CastMul
}

theorem (x Rat) LeftDistrib(y, z Rat) x*(y+z) == x*y + x*z {
	rewrite x.Repr(), y.Repr(), z.Repr()
	simp only AddMk, MulMk
	apply MkRatEq
	simp only CastMul
	ring
}

theorem (x Rat) ZeroMul() 0 * x == 0 {
	rewrite OfNatMk(0), x.Repr()
	simp only MulMk
	apply MkRatEq
	simp only CastMul
}

theorem OfNatSuccRat(n Nat) Rat(OfNat.ofNat(n + 1)) == Rat(OfNat.ofNat(n)) + 1 {
	rewrite OfNatMk(n + 1), OfNatMk(n), OfNatMk(1)
	simp only AddMk
}

theorem (x Rat) AddNeg() x + -x == 0 {
	rewrite x.Repr(), OfNatMk(0)
	simp only NegMk, AddMk
	apply MkRatEq
	simp only CastMul
	ring
}

instance RatCommRing CommRing[Rat] {
	CommSemiring: CommSemiring[Rat]{
		Add:         RatAdd,
		Mul:         RatMul,
		OfNat:       RatOfNat,
		Pow:         RatPow,
		AddAssoc:    Rat.AddAssoc,
		AddComm:     Rat.AddComm,
		ZeroAdd:     Rat.ZeroAdd,
		MulAssoc:    Rat.MulAssoc,
		MulComm:     Rat.MulComm,
		OneMul:      Rat.OneMul,
		LeftDistrib: Rat.LeftDistrib,
		ZeroMul:     Rat.ZeroMul,
		OfNatSucc:   OfNatSuccRat,
		PowZero:     func(a Rat) { Eq.Refl },
		PowSucc:     func(a Rat, n Nat) { Eq.Refl },
	},
	Neg:    RatNeg,
	Sub:    RatSub,
	AddNeg: Rat.AddNeg,
	SubEq:  func(a, b Rat) { Eq.Refl },
}

// Inequalities of integers scaled by a positive natural number.
theorem IntMulLeMul(a, b Int, k Nat, h a <= b) a * Int.OfNat(k) <= b * Int.OfNat(k) {
	var e NonNeg(Int.OfNat(k) * (b - a)) = NonNegScale(k, b-a, h)
	show NonNeg(b*Int.OfNat(k) - a*Int.OfNat(k))
	var r b*Int.OfNat(k) - a*Int.OfNat(k) == Int.OfNat(k)*(b-a) = proof { ring }
	rewrite r
	exact e
}

theorem IntLeOfMulLe(a, b Int, k Nat, hk 0 < k, h a * Int.OfNat(k) <= b * Int.OfNat(k)) a <= b {
	cases IntDecLe[a, b] {
	case IsTrue(y): exact y
	case IsFalse(n):
		var lt b + 1 <= a = proof { omega }
		var m (b + 1) * Int.OfNat(k) <= a * Int.OfNat(k) = IntMulLeMul(b+1, a, k, lt)
		var r (b + 1)*Int.OfNat(k) == b*Int.OfNat(k) + Int.OfNat(k) = proof { ring }
		rewrite r at m
		var kp Int.OfNat(1) <= Int.OfNat(k) = Nat.OfNatLe(1, k, hk)
		omega
	}
}

theorem IntMulLtMul(a, b Int, k Nat, hk 0 < k, h a < b) a * Int.OfNat(k) < b * Int.OfNat(k) {
	var m (a + 1) * Int.OfNat(k) <= b * Int.OfNat(k) = IntMulLeMul(a+1, b, k, h)
	var r (a + 1)*Int.OfNat(k) == a*Int.OfNat(k) + Int.OfNat(k) = proof { ring }
	rewrite r at m
	var kp Int.OfNat(1) <= Int.OfNat(k) = Nat.OfNatLe(1, k, hk)
	omega
}

theorem IntLtOfMulLt(a, b Int, k Nat, h a * Int.OfNat(k) < b * Int.OfNat(k)) a < b {
	cases IntDecLt[a, b] {
	case IsTrue(y): exact y
	case IsFalse(n):
		var le b <= a = proof { omega }
		var m b * Int.OfNat(k) <= a * Int.OfNat(k) = IntMulLeMul(b, a, k, le)
		omega
	}
}

theorem IntMulPos(a, b Int, ha 0 < a, hb 0 < b) 0 < a * b {
	cases a {
	case OfNat(m):
		cases b {
		case OfNat(n):
			show Int.OfNat(0) < Int.OfNat(m*n)
			var hm 0 < m = proof { omega }
			var hn 0 < n = proof { omega }
			exact Nat.OfNatLt(0, m*n, NatMulPos(m, n, hm, hn))
		case NegSucc(n): cases hb
		}
	case NegSucc(m): cases ha
	}
}

// Inverse and division, with Inv(0) == 0.
theorem NatAbsPos(a Int, h a != 0) 0 < a.NatAbs() {
	cases a {
	case OfNat(n):
		cases n {
		case Zero: exact False.Rec[motive: func(_ False) { 0 < Int.OfNat(0).NatAbs() }](h(Eq.Refl))
		case Succ(k):
			show 0 < k + 1
			omega
		}
	case NegSucc(n):
		show 0 < n + 1
		omega
	}
}

func (x Rat) Inv() Rat {
	if h := 0 < x.Num {
		MkRat(Int.OfNat(x.Den), x.Num.NatAbs(), NatAbsPos(x.Num, proof { omega }))
	} else if h2 := x.Num < 0 {
		MkRat(-Int.OfNat(x.Den), x.Num.NatAbs(), NatAbsPos(x.Num, proof { omega }))
	} else {
		OfNatRat(0)
	}
}

func (x Rat) Div(y Rat) Rat { x.Mul(y.Inv()) }

instance RatDiv Div[Rat] {div: Rat.Div}

// The order: by cross products, as the denominators are positive.
func (x Rat) Le(y Rat) Prop { x.Num * Int.OfNat(y.Den) <= y.Num * Int.OfNat(x.Den) }

func (x Rat) Lt(y Rat) Prop { x.Num * Int.OfNat(y.Den) < y.Num * Int.OfNat(x.Den) }

instance RatLE LE[Rat] {le: Rat.Le}

instance RatLT LT[Rat] {lt: Rat.Lt}

instance RatDecLe[x, y Rat] Decidable[x <= y] {IntDecLe[x.Num*Int.OfNat(y.Den), y.Num*Int.OfNat(x.Den)]}

instance RatDecLt[x, y Rat] Decidable[x < y] {IntDecLt[x.Num*Int.OfNat(y.Den), y.Num*Int.OfNat(x.Den)]}

// The order of fractions is that of their cross products.
theorem LeMk(n1 Int, d1 Nat, h1 0 < d1, n2 Int, d2 Nat, h2 0 < d2) MkRat(n1, d1, h1) <= MkRat(n2, d2, h2) <-> n1 * Int.OfNat(d2) <= n2 * Int.OfNat(d1) {
	var c1 MkRat(n1, d1, h1).Num * Int.OfNat(d1) == n1 * Int.OfNat(MkRat(n1, d1, h1).Den) = MkRatCross(n1, d1, h1)
	var c2 MkRat(n2, d2, h2).Num * Int.OfNat(d2) == n2 * Int.OfNat(MkRat(n2, d2, h2).Den) = MkRatCross(n2, d2, h2)
	var pa 0 < MkRat(n1, d1, h1).Den = MkRat(n1, d1, h1).DenPos
	var pb 0 < MkRat(n2, d2, h2).Den = MkRat(n2, d2, h2).DenPos
	// Both sides, times d1*d2 and times the denominators, are the same.
	var l MkRat(n1, d1, h1).Num * Int.OfNat(MkRat(n2, d2, h2).Den) * Int.OfNat(d1*d2) == n1 * Int.OfNat(d2) * Int.OfNat(MkRat(n1, d1, h1).Den*MkRat(n2, d2, h2).Den) = proof {
		simp only CastMul
		calc {
			MkRat(n1, d1, h1).Num * Int.OfNat(MkRat(n2, d2, h2).Den) * (Int.OfNat(d1)*Int.OfNat(d2)) == MkRat(n1, d1, h1).Num * Int.OfNat(d1) * (Int.OfNat(MkRat(n2, d2, h2).Den)*Int.OfNat(d2)) : proof { ring }
			_ == n1 * Int.OfNat(MkRat(n1, d1, h1).Den) * (Int.OfNat(MkRat(n2, d2, h2).Den)*Int.OfNat(d2))                                                                                        : proof { rewrite c1 }
			_ == n1 * Int.OfNat(d2) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(MkRat(n2, d2, h2).Den))                                                                                        : proof { ring }
		}
	}
	var r MkRat(n2, d2, h2).Num * Int.OfNat(MkRat(n1, d1, h1).Den) * Int.OfNat(d1*d2) == n2 * Int.OfNat(d1) * Int.OfNat(MkRat(n1, d1, h1).Den*MkRat(n2, d2, h2).Den) = proof {
		simp only CastMul
		calc {
			MkRat(n2, d2, h2).Num * Int.OfNat(MkRat(n1, d1, h1).Den) * (Int.OfNat(d1)*Int.OfNat(d2)) == MkRat(n2, d2, h2).Num * Int.OfNat(d2) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(d1)) : proof { ring }
			_ == n2 * Int.OfNat(MkRat(n2, d2, h2).Den) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(d1))                                                                                        : proof { rewrite c2 }
			_ == n2 * Int.OfNat(d1) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(MkRat(n2, d2, h2).Den))                                                                                        : proof { ring }
		}
	}
	constructor
	{
		intro h
		var m MkRat(n1, d1, h1).Num * Int.OfNat(MkRat(n2, d2, h2).Den) * Int.OfNat(d1*d2) <= MkRat(n2, d2, h2).Num * Int.OfNat(MkRat(n1, d1, h1).Den) * Int.OfNat(d1*d2) = IntMulLeMul(_, _, d1*d2, h)
		rewrite l, r at m
		exact IntLeOfMulLe(_, _, MkRat(n1, d1, h1).Den*MkRat(n2, d2, h2).Den, NatMulPos(_, _, pa, pb), m)
	}
	{
		intro h
		var m n1 * Int.OfNat(d2) * Int.OfNat(MkRat(n1, d1, h1).Den*MkRat(n2, d2, h2).Den) <= n2 * Int.OfNat(d1) * Int.OfNat(MkRat(n1, d1, h1).Den*MkRat(n2, d2, h2).Den) = IntMulLeMul(_, _, _, h)
		rewrite <-l, <-r at m
		exact IntLeOfMulLe(_, _, d1*d2, NatMulPos(_, _, h1, h2), m)
	}
}

// The strict order too.
theorem LtMk(n1 Int, d1 Nat, h1 0 < d1, n2 Int, d2 Nat, h2 0 < d2) MkRat(n1, d1, h1) < MkRat(n2, d2, h2) <-> n1 * Int.OfNat(d2) < n2 * Int.OfNat(d1) {
	var c1 MkRat(n1, d1, h1).Num * Int.OfNat(d1) == n1 * Int.OfNat(MkRat(n1, d1, h1).Den) = MkRatCross(n1, d1, h1)
	var c2 MkRat(n2, d2, h2).Num * Int.OfNat(d2) == n2 * Int.OfNat(MkRat(n2, d2, h2).Den) = MkRatCross(n2, d2, h2)
	var pa 0 < MkRat(n1, d1, h1).Den = MkRat(n1, d1, h1).DenPos
	var pb 0 < MkRat(n2, d2, h2).Den = MkRat(n2, d2, h2).DenPos
	// Both sides, times d1*d2 and times the denominators, are the same.
	var l MkRat(n1, d1, h1).Num * Int.OfNat(MkRat(n2, d2, h2).Den) * Int.OfNat(d1*d2) == n1 * Int.OfNat(d2) * Int.OfNat(MkRat(n1, d1, h1).Den*MkRat(n2, d2, h2).Den) = proof {
		simp only CastMul
		calc {
			MkRat(n1, d1, h1).Num * Int.OfNat(MkRat(n2, d2, h2).Den) * (Int.OfNat(d1)*Int.OfNat(d2)) == MkRat(n1, d1, h1).Num * Int.OfNat(d1) * (Int.OfNat(MkRat(n2, d2, h2).Den)*Int.OfNat(d2)) : proof { ring }
			_ == n1 * Int.OfNat(MkRat(n1, d1, h1).Den) * (Int.OfNat(MkRat(n2, d2, h2).Den)*Int.OfNat(d2))                                                                                        : proof { rewrite c1 }
			_ == n1 * Int.OfNat(d2) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(MkRat(n2, d2, h2).Den))                                                                                        : proof { ring }
		}
	}
	var r MkRat(n2, d2, h2).Num * Int.OfNat(MkRat(n1, d1, h1).Den) * Int.OfNat(d1*d2) == n2 * Int.OfNat(d1) * Int.OfNat(MkRat(n1, d1, h1).Den*MkRat(n2, d2, h2).Den) = proof {
		simp only CastMul
		calc {
			MkRat(n2, d2, h2).Num * Int.OfNat(MkRat(n1, d1, h1).Den) * (Int.OfNat(d1)*Int.OfNat(d2)) == MkRat(n2, d2, h2).Num * Int.OfNat(d2) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(d1)) : proof { ring }
			_ == n2 * Int.OfNat(MkRat(n2, d2, h2).Den) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(d1))                                                                                        : proof { rewrite c2 }
			_ == n2 * Int.OfNat(d1) * (Int.OfNat(MkRat(n1, d1, h1).Den)*Int.OfNat(MkRat(n2, d2, h2).Den))                                                                                        : proof { ring }
		}
	}
	constructor
	{
		intro h
		var m MkRat(n1, d1, h1).Num * Int.OfNat(MkRat(n2, d2, h2).Den) * Int.OfNat(d1*d2) < MkRat(n2, d2, h2).Num * Int.OfNat(MkRat(n1, d1, h1).Den) * Int.OfNat(d1*d2) = IntMulLtMul(_, _, d1*d2, NatMulPos(_, _, h1, h2), h)
		rewrite l, r at m
		exact IntLtOfMulLt(_, _, MkRat(n1, d1, h1).Den*MkRat(n2, d2, h2).Den, m)
	}
	{
		intro h
		var m n1 * Int.OfNat(d2) * Int.OfNat(MkRat(n1, d1, h1).Den*MkRat(n2, d2, h2).Den) < n2 * Int.OfNat(d1) * Int.OfNat(MkRat(n1, d1, h1).Den*MkRat(n2, d2, h2).Den) = IntMulLtMul(_, _, _, NatMulPos(_, _, pa, pb), h)
		rewrite <-l, <-r at m
		exact IntLtOfMulLt(_, _, d1*d2, m)
	}
}

theorem (a Int) OfNatNatAbsPos(h 0 < a) Int.OfNat(a.NatAbs()) == a {
	cases a {
	case OfNat(n):   rfl
	case NegSucc(n): cases h
	}
}

theorem (a Int) OfNatNatAbsNeg(h a < 0) Int.OfNat(a.NatAbs()) == -a {
	cases a {
	case OfNat(n):   omega
	case NegSucc(n): rfl
	}
}

// A rational with numerator 0 is 0.
theorem (x Rat) EqZero(h x.Num == 0) x == 0 {
	apply Ext
	show x.Num * Int.OfNat(1) == Int.OfNat(0) * Int.OfNat(x.Den)
	rewrite h
	ring
}

theorem (x Rat) MulInv(h x != 0) x * x.Inv() == 1 {
	var nz x.Num != 0 = func(e x.Num == 0) { h(x.EqZero(e)) }
	if hp := 0 < x.Num {
		simp only Rat.Inv, DitePos, hp
		var e x * MkRat(Int.OfNat(x.Den), x.Num.NatAbs(), NatAbsPos(x.Num, nz)) == MkRat(x.Num, x.Den, x.DenPos) * MkRat(Int.OfNat(x.Den), x.Num.NatAbs(), NatAbsPos(x.Num, nz)) = CongrArg(func(z Rat) { z * MkRat(Int.OfNat(x.Den), x.Num.NatAbs(), NatAbsPos(x.Num, nz)) }, x.Repr())
		rewrite e, OfNatMk(1), MulMk
		apply MkRatEq
		rewrite CastMul, x.Num.OfNatNatAbsPos(hp)
		ring
	} else {
		var hn x.Num < 0 = proof { omega }
		simp only Rat.Inv, DiteNeg, hp, DitePos, hn
		var e x * MkRat(-Int.OfNat(x.Den), x.Num.NatAbs(), NatAbsPos(x.Num, nz)) == MkRat(x.Num, x.Den, x.DenPos) * MkRat(-Int.OfNat(x.Den), x.Num.NatAbs(), NatAbsPos(x.Num, nz)) = CongrArg(func(z Rat) { z * MkRat(-Int.OfNat(x.Den), x.Num.NatAbs(), NatAbsPos(x.Num, nz)) }, x.Repr())
		rewrite e, OfNatMk(1), MulMk
		apply MkRatEq
		rewrite CastMul, x.Num.OfNatNatAbsNeg(hn)
		ring
	}
}

theorem InvZero() Rat(0).Inv() == 0 { decide }

theorem ZeroNeOne() Rat(0) != 1 { decide }

instance RatField Field[Rat] {
	CommRing:  RatCommRing,
	Div:       RatDiv,
	Inv:       Rat.Inv,
	MulInv:    Rat.MulInv,
	InvZero:   InvZero,
	DivEq:     func(a, b Rat) { Eq.Refl },
	ZeroNeOne: ZeroNeOne,
}

// The laws of the order.
theorem (x Rat) LeRefl() x <= x {
	show x.Num * Int.OfNat(x.Den) <= x.Num * Int.OfNat(x.Den)
	omega
}

theorem (x Rat) LeTrans(y, z Rat, h1 x <= y, h2 y <= z) x <= z {
	var a x.Num * Int.OfNat(y.Den) <= y.Num * Int.OfNat(x.Den) = h1
	var b y.Num * Int.OfNat(z.Den) <= z.Num * Int.OfNat(y.Den) = h2
	var a2 x.Num * Int.OfNat(y.Den) * Int.OfNat(z.Den) <= y.Num * Int.OfNat(x.Den) * Int.OfNat(z.Den) = IntMulLeMul(_, _, z.Den, a)
	var b2 y.Num * Int.OfNat(z.Den) * Int.OfNat(x.Den) <= z.Num * Int.OfNat(y.Den) * Int.OfNat(x.Den) = IntMulLeMul(_, _, x.Den, b)
	var e1 y.Num * Int.OfNat(x.Den) * Int.OfNat(z.Den) == y.Num * Int.OfNat(z.Den) * Int.OfNat(x.Den) = proof { ring }
	var e2 x.Num * Int.OfNat(y.Den) * Int.OfNat(z.Den) == x.Num * Int.OfNat(z.Den) * Int.OfNat(y.Den) = proof { ring }
	var e3 z.Num * Int.OfNat(y.Den) * Int.OfNat(x.Den) == z.Num * Int.OfNat(x.Den) * Int.OfNat(y.Den) = proof { ring }
	rewrite e1 at a2
	rewrite e2 at a2
	rewrite e3 at b2
	show x.Num * Int.OfNat(z.Den) <= z.Num * Int.OfNat(x.Den)
	apply IntLeOfMulLe(_, _, y.Den, y.DenPos)
	omega
}

theorem (x Rat) LeAntisymm(y Rat, h1 x <= y, h2 y <= x) x == y {
	var a x.Num * Int.OfNat(y.Den) <= y.Num * Int.OfNat(x.Den) = h1
	var b y.Num * Int.OfNat(x.Den) <= x.Num * Int.OfNat(y.Den) = h2
	apply Ext
	omega
}

theorem (x Rat) LeTotal(y Rat) x <= y || y <= x {
	show x.Num * Int.OfNat(y.Den) <= y.Num * Int.OfNat(x.Den) || y.Num * Int.OfNat(x.Den) <= x.Num * Int.OfNat(y.Den)
	omega
}

theorem (x Rat) LtIffLe(y Rat) x < y <-> x <= y && x != y {
	constructor
	{
		intro h
		var a x.Num * Int.OfNat(y.Den) < y.Num * Int.OfNat(x.Den) = h
		constructor
		{
			show x.Num * Int.OfNat(y.Den) <= y.Num * Int.OfNat(x.Den)
			omega
		}
		{
			intro e
			subst e
			omega
		}
	}
	{
		intro {h, ne}
		var a x.Num * Int.OfNat(y.Den) <= y.Num * Int.OfNat(x.Den) = h
		show x.Num * Int.OfNat(y.Den) < y.Num * Int.OfNat(x.Den)
		cases IntDecEq[x.Num*Int.OfNat(y.Den), y.Num*Int.OfNat(x.Den)] {
		case IsTrue(e):  exact False.Rec[motive: func(_ False) { x.Num * Int.OfNat(y.Den) < y.Num * Int.OfNat(x.Den) }](ne(Ext(x, y, e)))
		case IsFalse(e): omega
		}
	}
}

theorem (x Rat) AddLeAdd(y, z Rat, h x <= y) x + z <= y + z {
	var a NonNeg(y.Num*Int.OfNat(x.Den) - x.Num*Int.OfNat(y.Den)) = h
	rewrite x.Repr(), y.Repr(), z.Repr(), AddMk, AddMk
	apply (LeMk(_, _, _, _, _, _)).mpr
	show NonNeg((y.Num*Int.OfNat(z.Den) + z.Num*Int.OfNat(y.Den))*Int.OfNat(x.Den*z.Den) - (x.Num*Int.OfNat(z.Den)+z.Num*Int.OfNat(x.Den))*Int.OfNat(y.Den*z.Den))
	var e (y.Num*Int.OfNat(z.Den)+z.Num*Int.OfNat(y.Den))*Int.OfNat(x.Den*z.Den) - (x.Num*Int.OfNat(z.Den)+z.Num*Int.OfNat(x.Den))*Int.OfNat(y.Den*z.Den) == Int.OfNat(z.Den*z.Den)*(y.Num*Int.OfNat(x.Den)-x.Num*Int.OfNat(y.Den)) = proof {
		simp only CastMul
		ring
	}
	rewrite e
	exact NonNegScale(z.Den*z.Den, _, a)
}

theorem (x Rat) MulPos(y Rat, hx 0 < x, hy 0 < y) 0 < x * y {
	var a Int.OfNat(0) * Int.OfNat(x.Den) < x.Num * Int.OfNat(1) = hx
	var b Int.OfNat(0) * Int.OfNat(y.Den) < y.Num * Int.OfNat(1) = hy
	var p 0 < x.Num * y.Num = IntMulPos(x.Num, y.Num, proof { omega }, proof { omega })
	rewrite OfNatMk(0), x.Repr(), y.Repr(), MulMk
	apply (LtMk(_, _, _, _, _, _)).mpr
	show Int.OfNat(0) * Int.OfNat(x.Den*y.Den) < x.Num * y.Num * Int.OfNat(1)
	omega
}

theorem ZeroLtOne() Rat(0) < 1 { decide }

theorem (x Rat) LeOrLt(y Rat) x <= y || y < x {
	show x.Num * Int.OfNat(y.Den) <= y.Num * Int.OfNat(x.Den) || y.Num * Int.OfNat(x.Den) < x.Num * Int.OfNat(y.Den)
	omega
}

instance RatLinearOrderedField LinearOrderedField[Rat] {
	Field:      RatField,
	LE:         RatLE,
	LT:         RatLT,
	LeRefl:     Rat.LeRefl,
	LeTrans:    Rat.LeTrans,
	LeAntisymm: Rat.LeAntisymm,
	LeTotal:    Rat.LeTotal,
	LtIffLe:    Rat.LtIffLe,
	AddLeAdd:   Rat.AddLeAdd,
	MulPos:     Rat.MulPos,
	ZeroLtOne:  ZeroLtOne,
	LeOrLt:     Rat.LeOrLt,
}

// The fraction n/d of integers, reduced; 0 if d is 0, as n / 0 == 0.
func Frac(n, d Int) Rat {
	if h := 0 < d {
		MkRat(n, d.NatAbs(), NatAbsPos(d, proof { omega }))
	} else if h2 := d < 0 {
		MkRat(-n, d.NatAbs(), NatAbsPos(d, proof { omega }))
	} else {
		OfNatRat(0)
	}
}

// Integers as rationals.
func OfInt(n Int) Rat {
	Rat{
		n,
		1,
		OnePos,
		proof {
			show nat.Gcd(n.NatAbs(), 1) == 1
			rewrite nat.GcdComm(n.NatAbs(), 1)
			exact nat.GcdOneLeft(n.NatAbs())
		},
	}
}

instance NatToRat Coe[Nat, Rat] {coe: OfNatRat}

instance IntToRat Coe[Int, Rat] {coe: OfInt}

// The absolute value.
func (x Rat) Abs() Rat {
	Rat{
		Int.OfNat(x.Num.NatAbs()),
		x.Den,
		x.DenPos,
		proof {
			show nat.Gcd(x.Num.NatAbs(), x.Den) == 1
			exact x.Reduced
		},
	}
}

theorem NegSuccEq(k Nat) Int.NegSucc(k) == -Int.OfNat(k) - 1 {
	cases k {
	case Zero:    rfl
	case Succ(j): rfl
	}
}

// a divided by d, rounded down: the greatest q with q*d <= a.
func (a Int) FloorDiv(d Nat) Int {
	switch a {
	case OfNat(n):   Int.OfNat(n / d)
	case NegSucc(n): Int.NegSucc(n / d)
	}
}

// The greatest integer at most x, and the least at least x.
func (x Rat) Floor() Int { x.Num.FloorDiv(x.Den) }

func (x Rat) Ceil() Int { -(-x).Floor() }

theorem (a Int) FloorDivBounds(d Nat, hd 0 < d) a.FloorDiv(d) * Int.OfNat(d) <= a && a < (a.FloorDiv(d)+1) * Int.OfNat(d) {
	cases a {
	case OfNat(n):
		var e d*(n/d) + n%d == n = n.DivAddMod(d)
		var m n % d < d = n.ModLt(d, hd)
		var c Int.OfNat(d * (n / d)) == Int.OfNat(n/d) * Int.OfNat(d) = proof {
			rewrite Nat.MulComm(d, n/d)
		}
		var e2 Int.OfNat(d*(n/d)) + Int.OfNat(n%d) == Int.OfNat(n) = CongrArg(func(k Nat) { Int.OfNat(k) }, e)
		show Int.OfNat(n/d) * Int.OfNat(d) <= Int.OfNat(n) && Int.OfNat(n) < (Int.OfNat(n/d)+1) * Int.OfNat(d)
		var r (Int.OfNat(n / d) + 1)*Int.OfNat(d) == Int.OfNat(n/d)*Int.OfNat(d) + Int.OfNat(d) = proof { ring }
		rewrite r, <-c
		var m2 Int.OfNat(n % d) < Int.OfNat(d) = Nat.OfNatLt(n%d, d, m)
		var z 0 <= Int.OfNat(n%d) = (n % d).OfNatNonNeg()
		omega
	case NegSucc(n):
		var e d*(n/d) + n%d == n = n.DivAddMod(d)
		var m n % d < d = n.ModLt(d, hd)
		var e2 Int.OfNat(d*(n/d)) + Int.OfNat(n%d) == Int.OfNat(n) = CongrArg(func(k Nat) { Int.OfNat(k) }, e)
		var c Int.OfNat(d * (n / d)) == Int.OfNat(n/d) * Int.OfNat(d) = proof {
			rewrite Nat.MulComm(d, n/d)
		}
		var s1 Int.NegSucc(n / d) == -Int.OfNat(n/d) - 1 = NegSuccEq(n / d)
		var s2 Int.NegSucc(n) == -Int.OfNat(n) - 1 = NegSuccEq(n)
		show Int.NegSucc(n/d) * Int.OfNat(d) <= Int.NegSucc(n) && Int.NegSucc(n) < (Int.NegSucc(n/d)+1) * Int.OfNat(d)
		rewrite s1, s2
		var r1 (-Int.OfNat(n / d) - 1)*Int.OfNat(d) == -(Int.OfNat(n/d)*Int.OfNat(d)) - Int.OfNat(d) = proof { ring }
		var r2 (-Int.OfNat(n / d) - 1 + 1) * Int.OfNat(d) == -(Int.OfNat(n / d) * Int.OfNat(d)) = proof { ring }
		rewrite r1, r2, <-c
		var m2 Int.OfNat(n % d) < Int.OfNat(d) = Nat.OfNatLt(n%d, d, m)
		var z 0 <= Int.OfNat(n%d) = (n % d).OfNatNonNeg()
		omega
	}
}

// Floor bounds x from below, and Floor + 1 from above.
theorem (x Rat) FloorLe() OfInt(x.Floor()) <= x {
	var b x.Num.FloorDiv(x.Den) * Int.OfNat(x.Den) <= x.Num && x.Num < (x.Num.FloorDiv(x.Den)+1) * Int.OfNat(x.Den) = x.Num.FloorDivBounds(x.Den, x.DenPos)
	show x.Num.FloorDiv(x.Den) * Int.OfNat(x.Den) <= x.Num * Int.OfNat(1)
	var r x.Num * Int.OfNat(1) == x.Num = proof { ring }
	rewrite r
	exact b.left
}

theorem (x Rat) LtFloorAddOne() x < OfInt(x.Floor()+1) {
	var b x.Num.FloorDiv(x.Den) * Int.OfNat(x.Den) <= x.Num && x.Num < (x.Num.FloorDiv(x.Den)+1) * Int.OfNat(x.Den) = x.Num.FloorDivBounds(x.Den, x.DenPos)
	show x.Num * Int.OfNat(1) < (x.Num.FloorDiv(x.Den)+1) * Int.OfNat(x.Den)
	var r x.Num * Int.OfNat(1) == x.Num = proof { ring }
	rewrite r
	exact b.right
}
