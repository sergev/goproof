package p

// Embedding (§6.7.3), with the shape of an algebraic hierarchy, as
// structures.

type Semigroup[M Type] struct {
	op      func(a, b M) M
	opAssoc forall(a, b, c M) op(op(a, b), c) == op(a, op(b, c))
}

type Monoid[M Type] struct {
	Semigroup[M]
	unit   M
	unitOp forall(a M) op(unit, a) == a
}

type CommSemigroup[M Type] struct {
	Semigroup[M]
	opComm forall(a, b M) op(a, b) == op(b, a)
}

// Semigroup[M] is reached through Monoid and CommSemigroup: it is stored
// once, in Monoid, and CommSemigroup contributes only opComm.
type CommMonoid[M Type] struct {
	Monoid[M]
	CommSemigroup[M]
}

var [M Type]

#print CommMonoid
#check CommMonoid.CommSemigroup

// Booleans under and.
theorem AndAssoc(a, b, c Bool) and(and(a, b), c) == and(a, and(b, c)) {
	cases a
	all { rfl }
}

theorem TrueAnd(a Bool) and(true, a) == a { rfl }

theorem AndComm(a, b Bool) and(a, b) == and(b, a) {
	cases a
	all { cases b; all { rfl } }
}

func boolAnd() Semigroup[Bool] { {and, AndAssoc} }

// Embedded values are given under their type's name.
func boolMonoid() Monoid[Bool] { Monoid[Bool]{Semigroup: boolAnd(), unit: true, unitOp: TrueAnd} }

// A merged parent's remaining fields are given by their own names.
func boolComm() CommMonoid[Bool] { CommMonoid[Bool]{Monoid: boolMonoid(), opComm: AndComm} }

// Promoted fields, and the merged parent rebuilt.
theorem Promoted(m CommMonoid[M], a, b M) m.op(a, b) == m.op(b, a) { exact m.opComm(a, b) }

theorem Unit(m CommMonoid[M], a M) m.op(m.unit, a) == a { exact m.unitOp(a) }

theorem SameOp(m CommMonoid[M]) m.CommSemigroup.op == m.Semigroup.op { exact Eq.Refl }

#eval boolComm().op(true, false)
#eval boolComm().CommSemigroup.op(true, true)
#eval boolComm().unit
