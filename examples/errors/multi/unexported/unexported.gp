// errorcheck

package unexported

import "example.com/errors/lib"

// §6.3: another package's unexported names cannot be named.
func f(n Nat) Nat { lib.helper(n) } // ERROR "cannot refer to unexported name lib.helper"
