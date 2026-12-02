package prelude

// The algebraic classes of ring and linarith (spec §6.13, §7.8), over the
// classes of operators and numerals, so that their laws are stated, and
// used, with the operators users write.

// A commutative semiring. Numerals are sums of ones (OfNatSucc), and
// powers by natural numbers are products (PowZero, PowSucc).
type CommSemiring[R Type] interface {
	Add[R]
	Mul[R]
	OfNat[R]
	Pow[R]
	AddAssoc(a, b, c R) a + b + c == a + (b+c)
	AddComm(a, b R) a + b == b + a
	ZeroAdd(a R) 0 + a == a
	MulAssoc(a, b, c R) a * b * c == a * (b*c)
	MulComm(a, b R) a * b == b * a
	OneMul(a R) 1 * a == a
	LeftDistrib(a, b, c R) a*(b+c) == a*b + a*c
	ZeroMul(a R) 0 * a == 0
	OfNatSucc(n Nat) R(OfNat.ofNat(n + 1)) == OfNat.ofNat(n) + 1
	PowZero(a R) a^0 == 1
	PowSucc(a R, n Nat) a^(n+1) == a^n * a
}

// A commutative ring: a commutative semiring with negation and
// subtraction.
type CommRing[R Type] interface {
	CommSemiring[R]
	Neg[R]
	Sub[R]
	AddNeg(a R) a + -a == 0
	SubEq(a, b R) a - b == a + -b
}

instance NatCommSemiring CommSemiring[Nat] {
	Add:         NatAdd,
	Mul:         NatMul,
	OfNat:       NatOfNat,
	Pow:         NatPow,
	AddAssoc:    Nat.AddAssoc,
	AddComm:     Nat.AddComm,
	ZeroAdd:     Nat.ZeroAdd,
	MulAssoc:    Nat.MulAssoc,
	MulComm:     Nat.MulComm,
	OneMul:      Nat.OneMul,
	LeftDistrib: Nat.LeftDistrib,
	ZeroMul:     Nat.ZeroMul,
	OfNatSucc:   func(n Nat) { Eq.Refl },
	PowZero:     func(a Nat) { Eq.Refl },
	PowSucc:     func(a, n Nat) { Eq.Refl },
}

// Powers of integers by natural numbers.
func (a Int) Pow(n Nat) Int {
	switch n {
	case Zero:    Int.OfNat(1)
	case Succ(k): a.Pow(k).Mul(a)
	}
}

instance IntPow Pow[Int] {pow: Int.Pow}

instance IntCommRing CommRing[Int] {
	CommSemiring: CommSemiring[Int]{
		Add:         IntAdd,
		Mul:         IntMul,
		OfNat:       IntOfNat,
		Pow:         IntPow,
		AddAssoc:    Int.AddAssoc,
		AddComm:     Int.AddComm,
		ZeroAdd:     Int.ZeroAdd,
		MulAssoc:    Int.MulAssoc,
		MulComm:     Int.MulComm,
		OneMul:      Int.OneMul,
		LeftDistrib: Int.LeftDistrib,
		ZeroMul:     Int.ZeroMul,
		OfNatSucc:   func(n Nat) { Eq.Refl },
		PowZero:     func(a Int) { Eq.Refl },
		PowSucc:     func(a Int, n Nat) { Eq.Refl },
	},
	Neg:    IntNeg,
	Sub:    IntSub,
	AddNeg: Int.AddNeg,
	SubEq:  Int.SubEq,
}

// A field: a commutative ring with an inverse of every element but 0, and
// Inv(0) == 0, so that division is total, as in Lean.
type Field[K Type] interface {
	CommRing[K]
	Div[K]
	Inv(a K) K
	MulInv(a K, h a != 0) a * Inv(a) == 1
	InvZero() Inv(K(0)) == 0
	DivEq(a, b K) a / b == a * Inv(b)
	ZeroNeOne() K(0) != 1
}

// A linearly ordered field, as linarith needs it: a total order that
// addition preserves, in which products of positive elements are
// positive. LeOrLt decides between a <= b and b < a, constructively.
type LinearOrderedField[K Type] interface {
	Field[K]
	LE[K]
	LT[K]
	LeRefl(a K) a <= a
	LeTrans(a, b, c K, h1 a <= b, h2 b <= c) a <= c
	LeAntisymm(a, b K, h1 a <= b, h2 b <= a) a == b
	LeTotal(a, b K) a <= b || b <= a
	LtIffLe(a, b K) a < b <-> a <= b && a != b
	LeOrLt(a, b K) a <= b || b < a
	AddLeAdd(a, b, c K, h a <= b) a + c <= b + c
	MulPos(a, b K, ha 0 < a, hb 0 < b) 0 < a * b
	ZeroLtOne() K(0) < 1
}
