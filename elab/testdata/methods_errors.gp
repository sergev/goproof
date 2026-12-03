// errorcheck

package p

type Point struct {
	x, y Nat
}

func (p Point) x() Nat { 0 } // ERROR "x redeclared in Point"

func (p Point) f() Nat { 0 }

func (p Point) f() Nat { 1 } // ERROR "f redeclared in Point"

func (n Undefined) g() Nat { 0 } // ERROR "invalid receiver type Undefined"

axiom notSort() Nat

func (n notSort) g() Nat { 0 } // ERROR "invalid receiver type notSort"

func h() Nat { Point{1, 2}.nothing() } // ERROR "Point has no field or method nothing"

func (p Point) self() Nat { p.self() } // ERROR "cannot prove termination of self"

func (p Point) twice(p Nat) Nat { p } // ERROR "duplicate|redeclared|shadows"

// Receivers of auxiliary types (§6.7.2).
type Rose inductive {
	Node(cs List[Rose])
}

func (x Rose.Vec) bad() Nat { 0 } // ERROR "undefined: Rose.Vec"

func (x Rose.List) Cons() Nat { 0 } // ERROR "Cons redeclared in Rose.List: it is a member of the auxiliary type"
