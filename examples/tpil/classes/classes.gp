// Theorem Proving in Lean 4, chapter "Type Classes".
package classes

// From records to classes: first, the operation is passed by hand.

type AddRec[A Type] struct {
	add func(a, b A) A
}

func DoubleRec[A Type](s AddRec[A], x A) A { s.add(x, x) }

#eval DoubleRec(AddRec[Nat]{Nat.Add}, 10) // 20
#eval DoubleRec(AddRec[Nat]{Nat.Mul}, 10) // 100
#eval DoubleRec(AddRec[Int]{Int.Add}, 10) // 20

// Then an interface: instances are found by resolution. The prelude's
// Add, behind +, is such an interface; this one is a copy.

type Plus[A Type] interface {
	plus(a, b A) A
}

instance PlusNat Plus[Nat] {plus: Nat.Add}

instance PlusInt Plus[Int] {plus: Int.Add}

// [A Plus] would be short for [A Type, _ Plus[A]]; naming the instance
// parameter lets a caller pass one by key.
func Double[A Type, inst Plus[A]](x A) A { plus(x, x) }

#eval Double(10)      // 20
#eval Double(Int(10)) // Int.OfNat(20)

// Instances with instance parameters: lists, added elementwise.

func (xs List[A]) ZipWith[A Type](f func(a, b A) A, ys List[A]) List[A] {
	switch xs, ys {
	case Cons(a, s), Cons(b, t): Cons(f(a, b), s.ZipWith(f, t))
	default:                     Nil
	}
}

instance PlusList[A Plus] Plus[List[A]] {plus: func(xs, ys List[A]) { xs.ZipWith(plus, ys) }}

#eval plus(List[Nat]{1, 2}, {3, 4}) // {4, 6}

// Inhabited types.

type Inhabited[A Type] interface {
	Default A
}

instance InhabitedBool Inhabited[Bool] {Default: true}

instance InhabitedNat Inhabited[Nat] {Default: 0}

#eval Nat(Default)  // 0
#eval Bool(Default) // true

// Chaining instances.

// [A, B Inhabited] does not yet give both an instance (see README).
instance InhabitedProd[A Inhabited, B Inhabited] Inhabited[Prod[A, B]] {Default: {Default, Default}}

// A conversion to Prod[Nat, Bool] does not parse yet (see README), so a
// function gives the type.
func DefaultPair() Prod[Nat, Bool] { Default }

#eval DefaultPair // Prod.Mk(0, true)

instance InhabitedFunc[A Type, B Inhabited] Inhabited[A -> B] {Default: func(_ A) { Default }}

// An instance is a value: resolution builds it from the others.
func Foo() Inhabited[Prod[Nat, Nat]] { InhabitedProd }

theorem Ex() Foo.Default == Prod[Nat, Nat]{Default, Default} { rfl }

// Local instances: an instance is named, and can be passed explicitly.

type Point struct {
	x, y Nat
}

func AddPoint() Plus[Point] { {plus: func(a, b Point) { Point{a.x + b.x, a.y + b.y} }} }

func DoublePoint(p Point) Point { Double[inst: AddPoint](p) }

#eval DoublePoint({1, 2}) // Point.Mk(2, 4)

// Decidable propositions: if takes a decidable condition.

func Step(a, b, x Nat) Nat {
	if x < a || x > b { 0 } else { 1 }
}

#eval Step(2, 5, 1) // 0
#eval Step(2, 5, 3) // 1

theorem Decide1() 10 < 5 || 1 > 0 { decide }
theorem Decide2() !(True && False) { decide }
theorem Decide3() 10 * 20 == 200 { decide }
theorem Decide4() True && 2 == 1 + 1 { decide }

// Semigroups and their morphisms, with the carrier explicit: Goproof has
// no CoeSort or CoeFun, so S.carrier and f.mor are written out.

type Semigroup struct {
	carrier  Type
	mul      func(a, b carrier) carrier
	mulAssoc forall(a, b, c carrier) mul(mul(a, b), c) == mul(a, mul(b, c))
}

theorem (S Semigroup) Assoc(a, b, c S.carrier) S.mul(S.mul(a, b), c) == S.mul(a, S.mul(b, c)) {
	exact S.mulAssoc(a, b, c)
}

type Morphism[S1, S2 Semigroup] struct {
	mor     func(S1.carrier) S2.carrier
	respMul forall(a, b S1.carrier) mor(S1.mul(a, b)) == S2.mul(mor(a), mor(b))
}

theorem RespMul[S1, S2 Semigroup](f Morphism[S1, S2], a, b S1.carrier) f.mor(S1.mul(a, b)) == S2.mul(f.mor(a), f.mor(b)) {
	exact f.respMul(a, b)
}

theorem RespMul3[S1, S2 Semigroup](f Morphism[S1, S2], a S1.carrier) f.mor(S1.mul(S1.mul(a, a), a)) == S2.mul(S2.mul(f.mor(a), f.mor(a)), f.mor(a)) {
	calc {
		f.mor(S1.mul(S1.mul(a, a), a)) == S2.mul(f.mor(S1.mul(a, a)), f.mor(a)) : proof { rewrite RespMul(f) }
		_ == S2.mul(S2.mul(f.mor(a), f.mor(a)), f.mor(a))                       : proof { rewrite RespMul(f) }
	}
}

// The natural numbers under addition, and doubling as a morphism.

func NatAdd() Semigroup { {Nat, Nat.Add, func(a, b, c Nat) { a.AddAssoc(b, c) }} }

func DoubleMor() Morphism[NatAdd, NatAdd] {
	{func(n Nat) { 2 * n }, func(a, b Nat) { proof { show 2*(a+b) == 2*a + 2*b; omega } }}
}

#eval DoubleMor.mor(21) // 42
