// errorcheck

package ambig

import (
	"example.com/m/lib"
	"example.com/m/lib2"
)

func a(n Nat) Nat { n.Triple() } // ERROR "ambiguous selector Nat.Triple"

func b(n Nat) Nat { lib.Nat.Triple(n) + lib2.Nat.Triple(n) }

func c(n Nat) Nat { lib.Nat.Fact(n) }
