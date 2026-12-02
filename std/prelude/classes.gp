package prelude

// The classes behind operators and numerals (spec §5.7, §5.8). On Nat,
// the operators are the built-in functions directly; these instances
// are defined as them, so the two agree.

var [u, v, w Level]

type Add[A Type(u)] interface {
	add(a, b A) A
}

type Sub[A Type(u)] interface {
	sub(a, b A) A
}

type Mul[A Type(u)] interface {
	mul(a, b A) A
}

type Div[A Type(u)] interface {
	div(a, b A) A
}

type Mod[A Type(u)] interface {
	mod(a, b A) A
}

type Pow[A Type(u)] interface {
	pow(a A, n Nat) A
}

type Neg[A Type(u)] interface {
	neg(a A) A
}

type LT[A Type(u)] interface {
	lt(a, b A) Prop
}

type LE[A Type(u)] interface {
	le(a, b A) Prop
}

// The numerals of a type.
type OfNat[A Type(u)] interface {
	ofNat(n Nat) A
}

instance NatAdd Add[Nat] {add: Nat.Add}

instance NatSub Sub[Nat] {sub: Nat.Sub}

instance NatMul Mul[Nat] {mul: Nat.Mul}

instance NatDiv Div[Nat] {div: Nat.Div}

instance NatMod Mod[Nat] {mod: Nat.Mod}

instance NatPow Pow[Nat] {pow: Nat.Pow}

instance NatLT LT[Nat] {lt: func(a, b Nat) { a < b }}

instance NatLE LE[Nat] {le: func(a, b Nat) { a <= b }}

instance NatOfNat OfNat[Nat] {ofNat: func(n Nat) { n }}

// The order of the integers: a <= b when b - a is a natural number.
type NonNeg inductive(a Int) Prop {
	Mk(n Nat) : NonNeg(Int.OfNat(n))
}

func (a Int) Le(b Int) Prop { NonNeg(b.Sub(a)) }

func (a Int) Lt(b Int) Prop { a.Add(Int.OfNat(1)).Le(b) }

instance IntAdd Add[Int] {add: Int.Add}

instance IntSub Sub[Int] {sub: Int.Sub}

instance IntMul Mul[Int] {mul: Int.Mul}

instance IntNeg Neg[Int] {neg: Int.Neg}

instance IntLT LT[Int] {lt: Int.Lt}

instance IntLE LE[Int] {le: Int.Le}

instance IntOfNat OfNat[Int] {ofNat: Int.OfNat}

// Coercions, inserted by conversions T(e) (§5.6).
type Coe[A Type(u), B Type(v)] interface {
	coe(a A) B
}

instance NatToInt Coe[Nat, Int] {coe: Int.OfNat}

// The chaining of relations in calc (§7.6): a step r(a, b) followed by
// s(b, c) gives t(a, c).
type Trans[A Sort(u), r, s, t func(a, b A) Prop] interface {
	trans(a, b, c A, h1 r(a, b), h2 s(b, c)) t(a, c)
}

// == chains with any relation, on either side.
instance EqTrans[A Sort(u), r func(a, b A) Prop] Trans[A, func(a, b A) { a == b }, r, r] {
	trans: func(a, b, c A, h1 a == b, h2 r(b, c)) { Cast(CongrArg(func(x A) { r(x, c) }, h1.Symm()), h2) },
}

@priority(90)
instance TransEq[A Sort(u), r func(a, b A) Prop] Trans[A, r, func(a, b A) { a == b }, r] {
	trans: func(a, b, c A, h1 r(a, b), h2 b == c) { Cast(CongrArg(func(x A) { r(a, x) }, h2), h1) },
}

// The order of Nat.
instance NatLeLe Trans[Nat, func(a, b Nat) { a <= b }, func(a, b Nat) { a <= b }, func(a, b Nat) { a <= b }] {
	trans: func(a, b, c Nat, h1 a <= b, h2 b <= c) { a.LeTrans(b, c, h1, h2) },
}

instance NatLtLe Trans[Nat, func(a, b Nat) { a < b }, func(a, b Nat) { a <= b }, func(a, b Nat) { a < b }] {
	trans: func(a, b, c Nat, h1 a < b, h2 b <= c) { (a + 1).LeTrans(b, c, h1, h2) },
}

instance NatLeLt Trans[Nat, func(a, b Nat) { a <= b }, func(a, b Nat) { a < b }, func(a, b Nat) { a < b }] {
	trans: func(a, b, c Nat, h1 a <= b, h2 b < c) { (a + 1).LeTrans(b+1, c, h1, h2) },
}

instance NatLtLt Trans[Nat, func(a, b Nat) { a < b }, func(a, b Nat) { a < b }, func(a, b Nat) { a < b }] {
	trans: func(a, b, c Nat, h1 a < b, h2 b < c) { (a + 1).LeTrans(b+1, c, (a + 1).LeStep(b, h1), h2) },
}

// Index notation c[i] (§5.6).
type Index[C Type(u), I Type(v), E Type(w)] interface {
	index(c C, i I) E
}

// The orders of decreasing measures (§6.9).
type WellFoundedRelation[A Sort(u)] interface {
	rel(a, b A) Prop
	wf WellFounded[A, rel]
}

instance NatWfRel WellFoundedRelation[Nat] {rel: Nat.Lt, wf: NatLtWf}

instance ProdWfRel[A Type(u), B Type(v), ha WellFoundedRelation[A], hb WellFoundedRelation[B]] WellFoundedRelation[Prod[A, B]] {
	rel: Lex[A, B, ha.rel, hb.rel],
	wf:  LexWf(ha.wf, hb.wf),
}

// The bitwise operators (§5.7). Bool has instances; other types are left
// to libraries.
type BitAnd[A Type(u)] interface {
	bitAnd(a, b A) A
}

type BitOr[A Type(u)] interface {
	bitOr(a, b A) A
}

type BitXor[A Type(u)] interface {
	bitXor(a, b A) A
}

type Complement[A Type(u)] interface {
	complement(a A) A
}

type ShiftLeft[A Type(u)] interface {
	shiftLeft(a A, n Nat) A
}

type ShiftRight[A Type(u)] interface {
	shiftRight(a A, n Nat) A
}

instance BoolBitAnd BitAnd[Bool] {bitAnd: and}

instance BoolBitOr BitOr[Bool] {bitOr: or}

instance BoolBitXor BitXor[Bool] {bitXor: func(a, b Bool) { Bool.Rec[motive: func(_ Bool) { Bool }](b, not(b), a) }}

instance BoolComplement Complement[Bool] {complement: not}

// Types with a default value (spec §6.13). @derive(Inhabited) declares
// instances.
type Inhabited[A Sort(u)] interface {
	Default A
}

instance NatInhabited Inhabited[Nat] {Default: 0}

instance IntInhabited Inhabited[Int] {Default: Int.OfNat(0)}

instance BoolInhabited Inhabited[Bool] {Default: false}

instance CharInhabited Inhabited[Char] {Default: Char.OfNat(0)}

instance StringInhabited Inhabited[String] {Default: String.Mk(List.Nil)}

instance PropInhabited Inhabited[Prop] {Default: True}

instance TrueInhabited Inhabited[True] {Default: True.Intro}

instance ListInhabited[A Type(u)] Inhabited[List[A]] {Default: List.Nil}

instance ProdInhabited[A Type(u), B Type(v), a Inhabited[A], b Inhabited[B]] Inhabited[Prod[A, B]] {Default: Prod.Mk(Default, Default)}

instance FuncInhabited[A Sort(u), B Sort(v), b Inhabited[B]] Inhabited[func(x A) B] {Default: func(x A) { Default }}
