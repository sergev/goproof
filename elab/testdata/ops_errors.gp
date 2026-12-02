// errorcheck

package p

type Point struct {
	x, y Nat
}

// §5.7: logical operators take propositions.
func andNat(n Nat) Prop { n && True } // ERROR "n is not a proposition"

// §5.6: a conversion with no coercion, and one with two arguments.
func badConv() Nat { Nat(True) } // ERROR "cannot convert"
func twoArgs() Nat { Nat(1, 2) } // ERROR "one argument"

// Operators and numerals need instances (§5.7, §5.8).
func neg(n Nat) Nat { -n }                // ERROR "cannot find an instance of Neg\[Nat\]"
func boolAdd(a, b Bool) Bool { a + b }    // ERROR "cannot find an instance of Add\[Bool\]"
func boolLit() Bool { 1 }                 // ERROR "cannot find an instance of OfNat\[Bool\]"
func shift(n Nat) Nat { n << 1 }          // ERROR "cannot find an instance of ShiftLeft\[Nat\]"
func mixed(n Nat, b Bool) Prop { n == b } // ERROR "type mismatch"

// §5.1: selectors and unqualified constructors.
func noField(p Point) Nat { p.z } // ERROR "Point has no field or method z"
func notStruct(n Nat) Nat { n.x } // ERROR "Nat has no field or method x"
func noType() Nat { Nil }         // ERROR "undefined: Nil"

// §5.9: composite literals.
func missing() Point { Point{x: 1} }       // ERROR "missing field y"
func unknown() Point { Point{x: 1, z: 2} } // ERROR "unknown field z"
func few() Point { Point{1} }              // ERROR "too few values"
func notOne() Nat { Nat{} }                // ERROR "not a type with one constructor"

func anon() Nat {
	p := {1, 2} // ERROR "cannot infer the type of \{…\}"
	0
}

// A conversion without a coercion (§5.6).
func toNat(i Int) Nat { Nat(i) } // ERROR "cannot convert i to Nat"

// Conditions (§5.11).
func undecidable(p Prop) Nat {
	if p { 1 } else { 2 } // ERROR "cannot find an instance of Decidable\[p\]"
}

func notProp(n Nat) Nat {
	if n { 1 } else { 2 } // ERROR "n is not a proposition"
}

func decideNat(n Nat) Bool { decide(n) } // ERROR "decide takes a proposition"

// Index notation without an instance.
func noIndex(n Nat) Nat { n[0] } // ERROR "cannot index n: no instance of Index\[Nat, Nat, \?"
