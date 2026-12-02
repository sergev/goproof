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
