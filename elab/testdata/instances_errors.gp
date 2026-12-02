// errorcheck

package p

type Pointed[A Type] interface {
	point A
}

// §6.8: overlapping instances of equal priority in one package.
instance ZeroPoint Pointed[Nat] {point: 0}

instance OnePoint Pointed[Nat] {point: 1} // ERROR "overlaps with ZeroPoint"

// A generic instance does not overlap with a strict special case of it,
// but with another generic one.
instance AnyPoint[A Type, x A] Pointed[A] {point: x}

instance AnyPoint2[B Type, y B] Pointed[B] {point: y} // ERROR "overlaps with AnyPoint"

// §6.8: an instance type must be an interface.
instance NotIface Nat {} // ERROR "not an interface"
