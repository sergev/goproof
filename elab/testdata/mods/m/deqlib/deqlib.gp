package deqlib

type Point struct {
	X, Y Nat
}

type Tagged[A Type] struct {
	Tag String
	Val A
}
