package p

// Interfaces as classes (§6.7.4). Until instance resolution, instances
// are passed explicitly.

type Semigroup[M Type] interface {
	op(a, b M) M
	opAssoc(a, b, c M) op(op(a, b), c) == op(a, op(b, c))
}

type Monoid[M Type] interface {
	Semigroup[M]
	unit M
	unitOp(a M) op(unit, a) == a
}

#check op
#check Semigroup.opAssoc
#check Monoid.unit
#print Monoid

// An instance parameter, and the shorthand [M Semigroup].
func sq[M Type, s Semigroup[M]](x M) M { op[inst: s](x, x) }

func sq2[M Semigroup](x M) M { x }

#check sq
#check sq2

// Values of a class are built as structures.
theorem AndAssoc(a, b, c Bool) and(and(a, b), c) == and(a, and(b, c)) {
	cases a
	all { rfl }
}

func boolAnd() Semigroup[Bool] { {and, AndAssoc} }

#eval sq[s: boolAnd()](true)
#eval op[inst: boolAnd()](true, false)

theorem Assoc(a, b, c Bool) op[inst: boolAnd()](op[inst: boolAnd()](a, b), c) == op[inst: boolAnd()](a, op[inst: boolAnd()](b, c)) {
	exact opAssoc[inst: boolAnd()](a, b, c)
}

// Variables of a class.
var [N Semigroup]

func idN(x N) N { x }

#check idN
