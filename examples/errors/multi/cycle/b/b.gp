// errorcheck

package b

// §6.1: import cycles are errors.
import "example.com/errors/cycle/a" // ERROR "import cycle: example.com/errors/cycle/a imports example.com/errors/cycle/b imports example.com/errors/cycle/a"
