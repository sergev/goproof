// errorcheck

package instamb

import (
	"example.com/m/cls"
	"example.com/m/insta"
	"example.com/m/instb"
)

// §6.8: instances of unrelated packages are not ordered.
func p() Nat { cls.Pointed.Point } // ERROR "ambiguous instances of cls.Pointed\[Nat\]"

func q() Nat { cls.Pointed.Point[inst: insta.APoint] + cls.Pointed.Point[inst: instb.BPoint] }
