// errorcheck

package p

type Pointed[A Type] interface {
	point A
}

// §6.7.4: two interfaces may not declare the same member name.
type Named[A Type] interface {
	point A // ERROR "point already declared by interface Pointed"
}
