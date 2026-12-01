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

// Until M10, arithmetic is on Nat only, and numerals are Nats.
func neg(n Nat) Nat { -n }                // ERROR "operator - is not supported yet \(M10\)"
func boolAdd(a, b Bool) Bool { a + b }    // ERROR "operator \+ on Bool is not supported yet \(M10\)"
func boolLit() Bool { 1 }                 // ERROR "numerals of type Bool are not supported yet \(M10\)"
func shift(n Nat) Nat { n << 1 }          // ERROR "operator << is not supported yet \(M10\)"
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

// Features of later milestones.
func split(n Nat) Nat {
	a, b := n // ERROR "destructuring is not supported yet \(M6\)"
	a
}

func cond(n Nat) Nat {
	if n == 0 { 1 } else { 2 } // ERROR "if is not supported yet \(M10\)"
}
