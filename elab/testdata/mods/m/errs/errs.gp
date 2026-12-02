// errorcheck

package errs

import (
	"example.com/m/lib"
	"std/eq"      // ERROR "imported and not used"
	_ "std/logic" // ERROR "not supported yet \(M10\)"
)

func a(n Nat) Nat { lib.helper(n) } // ERROR "unexported name lib.helper"

func b(n Nat) Nat { lib.Missing(n) } // ERROR "undefined: lib.Missing"

func c() lib.Color { lib.Color.hidden } // ERROR "unexported name Color.hidden"
