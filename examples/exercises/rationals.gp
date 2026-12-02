package exercises

import "std/rat"

// Fractions compute: 1/2 + 1/3 is 5/6, by evaluation.
theorem HalfThird() rat.Rat(1)/2 + 1/3 == 5/6 { decide }

theorem ThirdLtHalf() rat.Rat(1) / 3 < 1 / 2 { decide }

// The geometric sum: (1 - r) * (1 + r + … + r^(n-1)) == 1 - r^n.
func geomSum(r rat.Rat, n Nat) rat.Rat {
	switch n {
	case Zero:    0
	case Succ(k): geomSum(r, k) + r^k
	}
}

theorem GeomSum(r rat.Rat, n Nat) (1 - r)*geomSum(r, n) == 1 - r^n {
	induction n {
	case Zero:
		show (1 - r)*0 == 1 - r^0
		ring
	case Succ(k, ih):
		show (1 - r)*(geomSum(r, k)+r^k) == 1 - r^(k+1)
		calc {
			(1 - r)*(geomSum(r, k)+r^k) == (1-r)*geomSum(r, k) + (1-r)*r^k : proof { ring }
			_ == 1 - r^k + (1-r)*r^k                                       : proof { rewrite ih }
			_ == 1 - r^(k+1)                                               : proof {
				rewrite PowSucc(r, k)
				ring
			}
		}
	}
}

// Rationals are a commutative ring: ring proves their identities.
theorem DiffSquaresRat(a, b rat.Rat) (a - b)*(a+b) == a^2 - b^2 { ring }

// The mean of two rationals lies between them.
theorem MeanBetween(x, y rat.Rat, h x < y) x < (x+y) / 2 && (x+y) / 2 < y {
	constructor
	linarith
	linarith
}
