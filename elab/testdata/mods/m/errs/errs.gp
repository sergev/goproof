// errorcheck

package errs

import (
	"example.com/m/lib"
	"std/eq"      // ERROR "imported and not used"
	_ "std/logic" // for instances only: never unused
)

func a(n Nat) Nat { lib.helper(n) } // ERROR "unexported name lib.helper"

func b(n Nat) Nat { lib.Missing(n) } // ERROR "undefined: lib.Missing"

func c() lib.Color { lib.Color.hidden } // ERROR "unexported name Color.hidden"

theorem funextNotFun(a, b Nat, h a == b) a == b {
	funext x // ERROR "not an equation between functions"
	exact h
}
