// Theorem Proving in Lean 4, chapter "Structures and Records".
package structs

// Declaring structures.

type Point[A Type] struct {
	x, y A
}

#check Point.Mk  // the constructor
#check Point.Rec // the eliminator

#eval Point[Nat]{10, 20}.x // 10
#eval Point[Nat]{10, 20}.y // 20

theorem XMk[A Type](a, b A) Point{a, b}.x == a { rfl }
theorem YMk[A Type](a, b A) Point{a, b}.y == b { rfl }

// Methods take the place of the namespace Point.

func (p Point[Nat]) Add(q Point[Nat]) Point[Nat] {
	{p.x + q.x, p.y + q.y}
}

func P() Point[Nat] { {1, 2} }
func Q() Point[Nat] { {3, 4} }

#eval P.Add(Q) // Point.Mk(4, 6)

func (p Point[Nat]) Smul(n Nat) Point[Nat] {
	{n * p.x, n * p.y}
}

#eval P.Smul(3) // Point.Mk(3, 6)

// A method is a function of its namespace, with the receiver first.
theorem SmulMethod(p Point[Nat]) p.Smul(3) == Point.Smul(p, 3) { rfl }

// Objects: keyed fields may come in any order.

func P10() Point[Nat] { {y: 20, x: 10} }

theorem P10x() P10.x == 10 { rfl }

// Inheritance: an embedded structure's fields are promoted.

type Color inductive {
	Red
	Green
	Blue
}

type ColorPoint[A Type] struct {
	Point[A]
	c Color
}

func Cp() ColorPoint[Nat] { {Point: {1, 2}, c: Color.Red} }

theorem CpX() Cp.x == 1 { rfl }
theorem CpPoint() Cp.Point == Point[Nat]{1, 2} { rfl }

type Point3[A Type] struct {
	x, y, z A
}

type RGBValue struct {
	red, green, blue Nat
}

type RedGreenPoint[A Type] struct {
	Point3[A]
	RGBValue
	noBlue blue == 0
}

func Rgp() RedGreenPoint[Nat] {
	{Point3: {10, 10, 20}, RGBValue: {200, 40, 0}, noBlue: Eq.Refl}
}

theorem RgpX() Rgp.x == 10 { rfl }
theorem RgpRed() Rgp.red == 200 { rfl }

// Structure update: Goproof has no { p with y := 3 }, so the fields are
// copied.
func R() Point3[Nat] {
	q := Point3[Nat]{5, 5, 5}
	{6, P.y, q.z}
}

theorem RX() R.x == 6 { rfl }
theorem RY() R.y == 2 { rfl }
theorem RZ() R.z == 5 { rfl }
