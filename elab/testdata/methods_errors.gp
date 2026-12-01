// errorcheck

package p

type Point struct {
	x, y Nat
}

func (p Point) x() Nat { 0 } // ERROR "x redeclared in Point"

func (p Point) f() Nat { 0 }

func (p Point) f() Nat { 1 } // ERROR "f redeclared in Point"

func (n Undefined) g() Nat { 0 } // ERROR "invalid receiver type Undefined"

func h() Nat { Point{1, 2}.nothing() } // ERROR "Point has no field or method nothing"

func (p Point) self() Nat { p.self() } // ERROR "recursion is not supported yet \(M6\)"

func (p Point) twice(p Nat) Nat { p } // ERROR "duplicate|redeclared|shadows"
