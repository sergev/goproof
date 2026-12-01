// errorcheck

package p

// §6.1: unused imports are errors.
import "std/classical"                        // ERROR "imported and not used"

type Box[A Type] inductive {
    Empty
    Full(x A)
}

// §5.3: no auto-bound implicits.
func size(b Box[A]) Nat { 0 }                 // ERROR "undefined: A"

// §5.1: an unqualified constructor needs an expected type.
func empty() Box[Nat] { Empty }
#check Empty                                  // ERROR "undefined: Empty"

// §6.2: a name may be declared only once.
func dup(n Nat) Nat { n }
func dup(n Nat) Nat { n }                     // ERROR "dup redeclared"

// §6.4: a parameter may not shadow a variable.
var [B Type]
func shadow(B Nat) Nat { B }                  // ERROR "shadows variable B"

// §6.4: a variable may not be used only in a body.
var k Nat
func bodyOnly() Nat { k }                     // ERROR "variable k .* only in the body"

// §6.10: unknown attributes, and attributes on the wrong declaration.
@fast                                         // ERROR "unknown attribute"
func attr() Nat { 0 }

@simp                                         // ERROR "only to theorems"
func notTheorem() Nat { 0 }
