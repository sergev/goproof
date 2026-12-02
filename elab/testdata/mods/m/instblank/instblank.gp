package instblank

import (
	"example.com/m/cls"
	_ "example.com/m/insta"
)

// An import for instances only (§6.1): insta's instance is a candidate.
func p() Nat { cls.Pointed.Point }

#eval p()
