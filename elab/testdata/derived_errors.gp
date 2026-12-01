// errorcheck

package p

// The names of derived constants are reserved in every type's namespace.
func (n Nat) Below() Nat { n } // ERROR "Below redeclared in Nat"

type T inductive {
	A
}

func (t T) CasesOn() Nat { 0 } // ERROR "CasesOn redeclared in T"

// A type in Prop has only CasesOn.
type P inductive Prop {
	Intro
}

#check P.CasesOn
#check P.Below // ERROR "Below"
