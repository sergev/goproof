// Derived instances of an imported package.
package dequse

import "example.com/m/deqlib"

type Seg struct {
	a, b deqlib.Point
}

#eval decide(deqlib.Point{1, 2} == {1, 2})            // true
#eval decide(deqlib.Tagged[Nat]{"x", 1} == {"x", 2})  // false
#eval decide(Seg{{0, 0}, {1, 1}} == {{0, 0}, {1, 1}}) // true
#check deqlib.Point.DecidableEq
