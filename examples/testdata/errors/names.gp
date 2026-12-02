// errorcheck

package p

type Box[A Type] inductive {
	Empty
	Full(x A)
}

// §5.3: no auto-bound implicits.
func size(b Box[A]) Nat { 0 } // ERROR "undefined: A"

// §5.1: an unqualified constructor needs an expected type.
func empty() Box[Nat] { Empty }
#check Empty // ERROR "undefined: Empty"

// §6.2: a name may be declared only once.
func dup(n Nat) Nat { n }
func dup(n Nat) Nat { n } // ERROR "dup redeclared"

// §6.10: unknown attributes, and attributes on the wrong declaration.
@fast // ERROR "unknown attribute"
func attr() Nat { 0 }

@simp // ERROR "only to theorems"
func notTheorem() Nat { 0 }

// Appendix B: an unknown name close to a known one gets a suggestion.
func double(n Nat) Nat { n + n }

func misspelled(n Nat) Nat { dubble(n) } // ERROR "undefined: dubble"

func misspelledCtor(n Nat) Nat { Nat.Sucs(n) } // ERROR "undefined: Nat.Sucs"
