package p

// The rules of §6.7.4 and §6.8 not covered by class.gp, instances.gp, and
// resolve.gp.

type Semigroup[M Type] interface {
	op(a, b M) M
}

type Monoid[M Type] interface {
	Semigroup[M]
	unit M
}

type CommSemigroup[M Type] interface {
	Semigroup[M]
	swap(a M) M
}

type CommMonoid[M Type] interface {
	Monoid[M]
	CommSemigroup[M]
}

// A member whose type starts with a parenthesis is written with func.
type Mapper[A Type] interface {
	f func(A) A
	twice(a A) f(f(a)) == f(f(a))
}

instance NatMapper Mapper[Nat] {f: func(n Nat) { n + 1 }, twice: func(a Nat) { Eq.Refl }}

#eval f[Nat](3)
#check twice[Nat](3)

// Declared before derived: the Semigroup[Bool] instance, not the one in
// the Monoid[Bool] instance.
instance BoolOr Semigroup[Bool] {op: or}

instance BoolAndMonoid Monoid[Bool] {Semigroup: Semigroup[Bool]{op: and}, unit: true}

#eval op(true, false)
#eval op[inst: BoolAndMonoid.Semigroup](true, false)

// Priority: the higher number comes first.
type Pointed[A Type] interface {
	point A
}

instance Low Pointed[Nat] {point: 1}

@priority(200)
instance High Pointed[Nat] {point: 2}

#eval point[Nat]

// Specificity: a strict special case comes first, also among generic
// instances.
instance ListPointed[B Type] Pointed[List[B]] {point: List.Nil}

instance NatListPointed Pointed[List[Nat]] {point: List.Cons(7, List.Nil)}

instance PairListPointed[B Type, C Type, b Pointed[B], c Pointed[C]] Pointed[List[Prod[B, C]]] {
	point: List.Cons({point, point}, List.Nil),
}

#eval point[List[Nat]]
#eval point[List[Bool]]
#eval point[List[Prod[Nat, Nat]]]

// Instance parameters in scope come first.
func withLocal(p Pointed[Nat]) Nat { point[Nat] }

#eval withLocal({5})

// Coherence: a CommMonoid[M] instance gives one Semigroup[M], whichever
// path reaches it.
theorem Coherent[M Type, c CommMonoid[M]](a, b M) op[inst: c.Monoid.Semigroup](a, b) == op[inst: c.CommSemigroup.Semigroup](a, b) {
	rfl
}
