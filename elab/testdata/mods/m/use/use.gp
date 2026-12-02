package use

import (
	"example.com/m/lib"
	l2 "example.com/m/lib"
)

func Quad(n Nat) Nat { lib.Double(lib.Double(n)) }

theorem QuadOne() Quad(1) == 4 { exact Eq.Refl }

theorem Again() l2.Double(3) == 6 { exact Eq.Refl }

func pick(c lib.Color) Nat {
	switch c {
	case Red:   1
	case Green: 2
	default:    3
	}
}

#check lib.DoubleTwo
#eval pick(lib.Color.Green)
#eval Quad(5)
