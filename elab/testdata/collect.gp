// errorcheck

package p

// Redeclarations, at package level and in a type's namespace.
axiom A() Prop
axiom A() Prop // ERROR "A redeclared in this package"

type T inductive {
	C
	C // ERROR "C redeclared in T"
}

// Attributes.
@simp
theorem S() True { exact True.Intro }

@simp // ERROR "only to theorems"
axiom B() Prop

@priority(10) // ERROR "only to instances"
axiom D() Prop

@fast // ERROR "unknown attribute @fast"
axiom E() Prop

@simp(1) // ERROR "no arguments"
theorem S2() True { exact True.Intro }

// Features of later milestones.
var [X Type] // ERROR "var declarations are not supported yet \(M5\)"

func (n Nat) double() Nat { n } // ERROR "methods are not supported yet \(M5\)"

func g(n Nat) Nat decreasing n { n } // ERROR "decreasing is not supported yet \(M6\)"

type I interface { // ERROR "interfaces are not supported yet \(M10\)"
	f Nat
}

type U struct {
	V // ERROR "embedded fields are not supported yet \(M10\)"
}

instance J U {} // ERROR "instances are not supported yet \(M10\)"

// Look-alike identifiers (§4.4.1).
func cop(x Nat) Nat { x }
func сор(x Nat) Nat { x }     // WARNING "сор looks like cop"
func bold(x, 𝐱 Nat) Nat { x } // WARNING "𝐱 looks like x"
func again(𝐱 Nat) Nat { 𝐱 }
