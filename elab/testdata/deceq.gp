// Decidable equality: lists, built-in types, and the instances derived
// for structures (§6.7.3).
package deceq

type Point struct {
	x, y Nat
}

type Pair[A, B Type] struct {
	fst A
	snd B
}

// A proof field takes no part.
type Pos struct {
	n Nat
	h n > 0
}

type Empty struct {
}

type Outer struct {
	p  Point
	q  Pair[Nat, Bool]
	ps List[Point]
}

var [A Type]

// A parameter from a variable.
type Box struct {
	v A
}

#eval decide(List[Nat]{1, 2} == {1, 2})
#eval decide(List[Nat]{1, 2} == {1, 3})
#eval decide("ab" == "ab")
#eval decide('a' == 'b')
#eval decide(Prod[Nat, Bool]{1, true} == {1, true})
#eval decide(Point{1, 2} == {1, 2})
#eval decide(Pair[Nat, Bool]{1, true} == {1, false})
#eval decide(Outer{{1, 2}, {3, true}, {{0, 0}}} == {{1, 2}, {3, true}, {{0, 0}}})
#eval decide(Outer{{1, 2}, {3, true}, {{0, 0}}} == {{1, 2}, {3, true}, {{0, 1}}})
#eval decide(Empty{} == {})
#eval decide(Pos{1, proof { omega }} == {1, proof { omega }})
#eval decide(Box[Nat]{1} == {2})
#check Pair.DecidableEq

func isOrigin(p Point) Bool { if p == Point{0, 0} { true } else { false } }

#eval isOrigin({0, 0})
#eval isOrigin({0, 1})

func count(xs List[Nat], x Nat) Nat {
	switch xs {
	case {}:         0
	case Cons(y, t): if x == y { 1 + count(t, x) } else { count(t, x) }
	}
}

#eval count({1, 2, 1}, 1)

theorem PointNe() Point{1, 2} != {1, 3} { decide }

// A declared instance takes precedence over the derived one.
type Mod2 struct {
	n Nat
}

instance Mod2Eq DecidableEq[Mod2] {decEq: Mod2.DecidableEq.decEq}

#eval decide(Mod2{4} == {4})
