// Package algebra declares the algebraic hierarchy as interfaces, generic
// lemmas over it, and its instances for Nat and Int (spec §6.7.4, §6.8).
package algebra

import (
	"std/int"
	"std/nat"
)

// A semigroup, written with Op.
type Semigroup[M Type] interface {
	Op(a, b M) M
	OpAssoc(a, b, c M) Op(Op(a, b), c) == Op(a, Op(b, c))
}

type Monoid[M Type] interface {
	Semigroup[M]
	Unit M
	UnitOp(a M) Op(Unit, a) == a
	OpUnit(a M) Op(a, Unit) == a
}

type CommMonoid[M Type] interface {
	Monoid[M]
	OpComm(a, b M) Op(a, b) == Op(b, a)
}

type Group[M Type] interface {
	Monoid[M]
	Inv(a M) M
	InvOp(a M) Op(Inv(a), a) == Unit
}

// Monoid[M] is reached through both Group and CommMonoid; the two paths
// are merged into one copy.
type CommGroup[M Type] interface {
	Group[M]
	CommMonoid[M]
}

// A semiring has its own names: its two monoids are not one.
type Semiring[R Type] interface {
	Zero R
	One  R
	Plus(a, b R) R
	Times(a, b R) R
	PlusAssoc(a, b, c R) Plus(Plus(a, b), c) == Plus(a, Plus(b, c))
	PlusComm(a, b R) Plus(a, b) == Plus(b, a)
	ZeroPlus(a R) Plus(Zero, a) == a
	TimesAssoc(a, b, c R) Times(Times(a, b), c) == Times(a, Times(b, c))
	OneTimes(a R) Times(One, a) == a
	TimesOne(a R) Times(a, One) == a
	LeftDistrib(a, b, c R) Times(a, Plus(b, c)) == Plus(Times(a, b), Times(a, c))
	RightDistrib(a, b, c R) Times(Plus(a, b), c) == Plus(Times(a, c), Times(b, c))
	ZeroTimes(a R) Times(Zero, a) == Zero
	TimesZero(a R) Times(a, Zero) == Zero
}

type Ring[R Type] interface {
	Semiring[R]
	Negate(a R) R
	NegatePlus(a R) Plus(Negate(a), a) == Zero
}

type CommRing[R Type] interface {
	Ring[R]
	TimesComm(a, b R) Times(a, b) == Times(b, a)
}

// The unit of a monoid is unique.
theorem UnitUnique[M Monoid](e M, h forall(a M) Op(e, a) == a) e == Unit {
	calc {
		e == Op(e, Unit) : OpUnit(e).Symm()
		_ == Unit        : h(Unit)
	}
}

// Powers in a monoid.
func Npow[M Monoid](x M, n Nat) M {
	switch n {
	case Zero:    Unit
	case Succ(k): Op(Npow(x, k), x)
	}
}

theorem NpowZero[M Monoid](x M) Npow(x, 0) == Unit { rfl }

theorem NpowOne[M Monoid](x M) Npow(x, 1) == x { exact UnitOp(x) }

theorem NpowAdd[M Monoid](x M, m, n Nat) Npow(x, m+n) == Op(Npow(x, m), Npow(x, n)) {
	induction n {
	case Zero: exact OpUnit(Npow(x, m)).Symm()
	case Succ(k, ih):
		show Op(Npow(x, m+k), x) == Op(Npow(x, m), Op(Npow(x, k), x))
		rewrite ih
		exact OpAssoc(Npow(x, m), Npow(x, k), x)
	}
}

// In a group, the inverse is also a right inverse.
theorem OpInv[M Group](a M) Op(a, Inv(a)) == Unit {
	calc {
		Op(a, Inv(a)) == Op(Unit, Op(a, Inv(a)))        : UnitOp(Op(a, Inv(a))).Symm()
		_ == Op(Op(Inv(Inv(a)), Inv(a)), Op(a, Inv(a))) : proof { rewrite InvOp(Inv(a)) }
		_ == Op(Inv(Inv(a)), Op(Inv(a), Op(a, Inv(a)))) : OpAssoc(Inv(Inv(a)), Inv(a), Op(a, Inv(a)))
		_ == Op(Inv(Inv(a)), Op(Op(Inv(a), a), Inv(a))) : proof { rewrite OpAssoc(Inv(a), a, Inv(a)) }
		_ == Op(Inv(Inv(a)), Inv(a))                    : proof { rewrite InvOp(a), UnitOp(Inv(a)) }
		_ == Unit                                       : InvOp(Inv(a))
	}
}

// In a semiring, Zero is also a right unit.
theorem PlusZero[R Semiring](a R) Plus(a, Zero) == a {
	rewrite PlusComm(a, Zero)
	exact ZeroPlus(a)
}

// Nat under addition, and as a semiring.
instance NatAddSemigroup Semigroup[Nat] {Op: Nat.Add, OpAssoc: Nat.AddAssoc}

instance NatAddMonoid Monoid[Nat] {
	Semigroup: NatAddSemigroup,
	Unit:      0,
	UnitOp:    Nat.ZeroAdd,
	OpUnit:    Nat.AddZero,
}

instance NatAddCommMonoid CommMonoid[Nat] {Monoid: NatAddMonoid, OpComm: Nat.AddComm}

instance NatSemiring Semiring[Nat] {
	Zero:         0,
	One:          1,
	Plus:         Nat.Add,
	Times:        Nat.Mul,
	PlusAssoc:    Nat.AddAssoc,
	PlusComm:     Nat.AddComm,
	ZeroPlus:     Nat.ZeroAdd,
	TimesAssoc:   Nat.MulAssoc,
	OneTimes:     Nat.OneMul,
	TimesOne:     Nat.MulOne,
	LeftDistrib:  Nat.LeftDistrib,
	RightDistrib: Nat.RightDistrib,
	ZeroTimes:    Nat.ZeroMul,
	TimesZero:    Nat.MulZero,
}

// Int under addition, and as a commutative ring.
theorem intNegAdd(x Int) -x + x == 0 {
	rewrite (-x).AddComm(x)
	exact x.AddNeg()
}

theorem intZeroMul(x Int) 0 * x == 0 {
	rewrite Int.OfNat(0).MulComm(x)
	exact x.MulZero()
}

instance IntAddSemigroup Semigroup[Int] {Op: Int.Add, OpAssoc: Int.AddAssoc}

instance IntAddMonoid Monoid[Int] {
	Semigroup: IntAddSemigroup,
	Unit:      0,
	UnitOp:    Int.ZeroAdd,
	OpUnit:    Int.AddZero,
}

instance IntAddCommMonoid CommMonoid[Int] {Monoid: IntAddMonoid, OpComm: Int.AddComm}

instance IntAddGroup Group[Int] {Monoid: IntAddMonoid, Inv: Int.Neg, InvOp: intNegAdd}

instance IntAddCommGroup CommGroup[Int] {Group: IntAddGroup, OpComm: Int.AddComm}

instance IntSemiring Semiring[Int] {
	Zero:         0,
	One:          1,
	Plus:         Int.Add,
	Times:        Int.Mul,
	PlusAssoc:    Int.AddAssoc,
	PlusComm:     Int.AddComm,
	ZeroPlus:     Int.ZeroAdd,
	TimesAssoc:   Int.MulAssoc,
	OneTimes:     Int.OneMul,
	TimesOne:     Int.MulOne,
	LeftDistrib:  Int.LeftDistrib,
	RightDistrib: Int.RightDistrib,
	ZeroTimes:    intZeroMul,
	TimesZero:    Int.MulZero,
}

instance IntRing Ring[Int] {Semiring: IntSemiring, Negate: Int.Neg, NegatePlus: intNegAdd}

instance IntCommRing CommRing[Int] {Ring: IntRing, TimesComm: Int.MulComm}

// The generic lemmas at Int, with the instances resolved.
theorem intUnitUnique(e Int, h forall(a Int) e + a == a) e == 0 { exact UnitUnique(e, h) }

theorem intNpow() Npow(Int.NegSucc(1), 3) == -6 { rfl }

theorem intNpowAdd(x Int, m, n Nat) Npow(x, m+n) == Npow(x, m) + Npow(x, n) { exact NpowAdd(x, m, n) }

theorem intAddInv(a Int) a + -a == 0 { exact OpInv(a) }
