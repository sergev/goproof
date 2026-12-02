// Package order declares preorders, partial orders, and linear orders as
// classes over the prelude's LE and LT, generic lemmas about them, Min and
// Max, and instances for Nat, Int, and Bool.
package order

// A reflexive and transitive <=, with < its strict part.
type Preorder[A Type] interface {
	LE[A]
	LT[A]
	LeRefl(a A) a <= a
	LeTrans(a, b, c A, h1 a <= b, h2 b <= c) a <= c
	LtIffLeNotLe(a, b A) a < b <-> a <= b && !(b <= a)
}

// An antisymmetric preorder.
type PartialOrder[A Type] interface {
	Preorder[A]
	LeAntisymm(a, b A, h1 a <= b, h2 b <= a) a == b
}

// A total partial order, with decidable <=.
type LinearOrder[A Type] interface {
	PartialOrder[A]
	LeTotal(a, b A) a <= b || b <= a
	DecLe(a, b A) Decidable[a <= b]
}
