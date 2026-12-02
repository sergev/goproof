// errorcheck

package p

type Pointed[A Type] interface {
	point A
}

// §6.8: overlapping instances of equal priority in one package.
instance ZeroPoint Pointed[Nat] {point: 0}
instance OnePoint Pointed[Nat] {point: 1} // ERROR "overlaps with ZeroPoint"

// §6.8: an instance type must be an interface.
instance NotIface Nat {} // ERROR "not an interface"

// §6.7.4: two interfaces may not declare the same member name.
type Named[A Type] interface {
	point A // ERROR "point already declared"
}

// §6.7.3: different embedded structures may not contribute the same field.
type Left struct {
	val Nat
}

type Right struct {
	val Nat
}

type Both struct { // ERROR "val .* Left .* Right"
	Left
	Right
}

// §5.11: the condition of if must be decidable.
func undecidable(p Prop) Nat {
	if p { 0 } else { 1 } // ERROR "Decidable"
}

// §6.2: a recursive group may not contain an instance.
instance Loop Pointed[Bool] {point: loop()} // ERROR "invalid recursion through instance Loop"

func loop() Bool { point[inst: Loop] }

// §6.7.3: a structure with a function field has no decidable equality.
type Fn struct {
	f func(Nat) Nat
}

func sameFn(a, b Fn) Nat {
	if a == b { 0 } else { 1 } // ERROR "Decidable"
}

// §6.7.3: nor has a structure over a type parameter without one.
func samePair[A Type](a, b Prod[A, A]) Nat {
	if a == b { 0 } else { 1 } // ERROR "Decidable"
}
