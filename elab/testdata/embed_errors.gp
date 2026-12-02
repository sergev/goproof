// errorcheck

package p

// §6.7.3: different embedded structures may not contribute the same field.
type Left struct {
	val Nat
}

type Right struct {
	val Nat
}

type Both struct { // ERROR "val is a field of both Left and Right"
	Left
	Right
}

// Only structures can be embedded.
type Bad struct {
	Nat // ERROR "cannot embed Nat: it is not a structure"
}
