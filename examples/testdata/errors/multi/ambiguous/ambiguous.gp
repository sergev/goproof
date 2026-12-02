// errorcheck

package ambiguous

import (
	"example.com/errors/lib"
	"example.com/errors/lib2"
)

// §6.5: two visible methods of one name on a type.
func f(n Nat) Nat { n.Twice() } // ERROR "ambiguous selector Nat.Twice"

// The qualified form names one of them.
func g(n Nat) Nat { lib.Nat.Twice(n) + lib2.Nat.Twice(n) }
