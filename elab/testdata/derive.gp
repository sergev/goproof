package derive

// @derive (§6.10): an enumeration.
@derive(DecidableEq, Inhabited)
type Color inductive {
	Red
	Green
	Blue
}

theorem Distinct() Color.Red != Color.Blue { decide }

theorem Same() Color.Green == Color.Green { decide }

#eval Default[A: Color]
#check Color.DecEq

// A recursive, parameterized type: DecEq recurses on the subtrees, and
// takes an instance for A.
@derive(DecidableEq, Inhabited)
type Tree[A Type] inductive {
	Leaf
	Node(l Tree[A], x A, r Tree[A])
}

theorem TreeNe() Tree.Node(Tree.Leaf, 1, Tree.Leaf) != Tree.Node(Tree.Leaf, 2, Tree.Leaf) { decide }

theorem TreeEq() Tree.Node(Tree.Leaf, Bool.true, Tree.Leaf) == Tree.Node(Tree.Leaf, Bool.true, Tree.Leaf) { decide }

#check Tree.DecidableEq
#eval Default[A: Tree[Nat]]

// Inhabited takes the first constructor that has values, with instances
// for the parameters only if it needs them.
@derive(Inhabited)
type Box[A Type] inductive {
	Mk(x A)
}

#check Box.Inhabited
#eval Default[A: Box[Nat]]

@derive(Inhabited)
type Stream2 inductive {
	More(x Nat, s Stream2)
	Done(x Bool)
}

#eval Default[A: Stream2]

// Structures: DecidableEq replaces the automatic instance.
@derive(DecidableEq, Inhabited)
type Point struct {
	x, y Nat
}

theorem PointNe() Point{1, 2} != Point{2, 1} { decide }

#eval Default[A: Point]

// Proof fields are skipped.
@derive(DecidableEq)
type Pos inductive {
	Mk(n Nat, h 0 < n)
}

theorem PosEq() Pos.Mk(1, proof { decide }) == Pos.Mk(1, proof { omega }) { decide }
