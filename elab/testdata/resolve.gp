package p

// Instance resolution (§6.8).

type Semigroup[M Type] interface {
	op(a, b M) M
	opAssoc(a, b, c M) op(op(a, b), c) == op(a, op(b, c))
}

type Monoid[M Type] interface {
	Semigroup[M]
	unit M
	unitOp(a M) op(unit, a) == a
	opUnit(a M) op(a, unit) == a
}

type CommSemigroup[M Type] interface {
	Semigroup[M]
	opComm(a, b M) op(a, b) == op(b, a)
}

type CommMonoid[M Type] interface {
	Monoid[M]
	CommSemigroup[M]
}

theorem AndAssoc(a, b, c Bool) and(and(a, b), c) == and(a, and(b, c)) {
	cases a
	all { rfl }
}

instance BoolAnd Semigroup[Bool] {
	op:      and,
	opAssoc: AndAssoc,
}

instance BoolAndMonoid Monoid[Bool] {
	Semigroup: BoolAnd,
	unit:      true,
	unitOp:    func(a Bool) { Eq.Refl },
	opUnit:    func(a Bool) { proof { cases a; all { rfl } } },
}

instance BoolAndComm CommMonoid[Bool] {
	Monoid: BoolAndMonoid,
	opComm: func(a, b Bool) { proof { cases a; all { cases b; all { rfl } } } },
}

// Members find their instances.
#eval op(true, false)
#eval unit[Bool]

theorem Comm(a, b Bool) op(a, b) == op(b, a) { exact opComm(a, b) }

// Generic definitions over [M Monoid]: the Semigroup instance is derived
// from the Monoid one, by embedding.
var [M Monoid]

func npow(x M, n Nat) M {
	switch n {
	case Zero:    unit
	case Succ(k): op(npow(x, k), x)
	}
}

theorem UnitUnique(e M, h forall(a M) op(e, a) == a) e == unit {
	calc {
		e == op(e, unit) : (opUnit(e)).Symm()
		_ == unit        : h(unit)
	}
}

#eval npow(false, 3)
#eval npow(true, 3)

// A generic instance with an instance parameter.
type Pointed[A Type] interface {
	point A
}

instance PointedOfMonoid[A Type, m Monoid[A]] Pointed[A] {point: unit}

#eval point[Bool]

// Lists form a monoid under append, generically.
var [A Type]

func (xs List[A]) app(ys List[A]) List[A] {
	switch xs {
	case Nil:        ys
	case Cons(x, r): Cons(x, r.app(ys))
	}
}

theorem (xs List[A]) AppAssoc(ys, zs List[A]) xs.app(ys).app(zs) == xs.app(ys.app(zs)) {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.app
		rewrite ih
	}
}

theorem (xs List[A]) AppNil() xs.app(List.Nil) == xs {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.app
		rewrite ih
	}
}

instance ListMonoid[B Type] Monoid[List[B]] {
	Semigroup: Semigroup[List[B]]{op: List.app, opAssoc: List.AppAssoc},
	unit:      List.Nil,
	unitOp:    func(xs List[B]) { Eq.Refl },
	opUnit:    List.AppNil,
}

#eval npow(List.Cons(1, List.Cons(2, List.Nil)), 2)
