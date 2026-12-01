// errorcheck

package p

// §6.1: unused imports are errors.
import "std/classical" // ERROR "imported and not used"
