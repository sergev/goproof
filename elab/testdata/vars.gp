package p

// Package-level variables (§6.4).

var [u Level]
var [A Sort(u)]
var [a, b, c A]

theorem Symm(h a == b) b == a {
	exact Eq.Rec[motive: func(x A, _ a == x) { x == a }](Refl, h)
}

theorem Trans(h1 a == b, h2 b == c) a == c {
	exact Eq.Rec[motive: func(x A, _ b == x) { a == x }](h1, h2)
}

// Only the variables the signature mentions are included.
theorem Self() a == a { exact Refl }

var (
	n, m Nat
	xs   List[Nat]
)

theorem AddZero() n + 0 == n { exact Refl }

theorem ConsNe() List.Cons(n, xs) == List.Cons(n, xs) { exact Refl }

// Variables in inductive types become their first parameters.
var [T Type]

type Tree inductive {
	Leaf(x T)
	Node(l, r Tree[T])
}

func leaf() Tree[Nat] { Leaf(1) }

// A type alias with a variable.
type Pred = T -> Prop

#print Symm
#print Self
#print AddZero
#print ConsNe
#print Tree
#print Pred
