package prelude

// The classes behind operators and numerals (spec §5.7, §5.8). On Nat,
// the operators are the built-in functions directly; these instances
// are defined as them, so the two agree.

var [u, v Level]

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
