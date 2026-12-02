package instover

import (
	"example.com/m/cls"
	"example.com/m/insta"
	"example.com/m/instb"
)

// An instance of this package comes first (§6.8, rule 3).
instance Mine cls.Pointed[Nat] {Point: insta.APoint.Point}

func p() Nat { cls.Pointed.Point }

func q() Nat { instb.BPoint.Point }

#eval p()
