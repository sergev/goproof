package p

// Instance declarations (§6.8).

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

// A generic instance.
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

// Instances are used by name, until resolution.
#check BoolAndMonoid
#check ListMonoid
#eval op[inst: BoolAnd](true, false)
#eval op[inst: ListMonoid[Nat].Semigroup](List.Cons(1, List.Nil), List.Cons(2, List.Nil))

// A lower priority makes two instances of one class not overlap.
@priority(50)
instance BoolOr Semigroup[Bool] {
	op:      or,
	opAssoc: func(a, b, c Bool) { proof { cases a; all { rfl } } },
}
