package p

// ring (§7.8): equations of commutative semirings and rings, by
// reflection.

theorem Square(a, b Int) (a + b) * (a + b) == a*a + 2*a*b + b*b { ring }

theorem DiffSquares(a, b Int) (a - b) * (a + b) == a*a - b*b { ring }

theorem NatCube(x Nat) (x + 1)^3 == x^3 + 3*x^2 + 3*x + 1 { ring }

// Subtraction on Nat is an atom.
theorem NatSub(a, b Nat) (a - b) * 2 == (a - b) + (a - b) { ring }

theorem Negations(x, y Int) -(-x) * y - x * (y - 1) == x { ring }

// Over any commutative ring.
theorem Generic[R CommRing](a, b R) (a + b) * (a - b) == a*a - b*b { ring }

// A user's instance: the unit ring, whose laws hold by computation.
type Unit struct{}

instance UnitRing CommRing[Unit] {
	CommSemiring: CommSemiring[Unit]{
		Add:         Add[Unit]{func(a, b Unit) { Unit{} }},
		Mul:         Mul[Unit]{func(a, b Unit) { Unit{} }},
		OfNat:       OfNat[Unit]{func(n Nat) { Unit{} }},
		Pow:         Pow[Unit]{func(a Unit, n Nat) { Unit{} }},
		AddAssoc:    func(a, b, c Unit) { Eq.Refl },
		AddComm:     func(a, b Unit) { Eq.Refl },
		ZeroAdd:     func(a Unit) { Eq.Refl },
		MulAssoc:    func(a, b, c Unit) { Eq.Refl },
		MulComm:     func(a, b Unit) { Eq.Refl },
		OneMul:      func(a Unit) { Eq.Refl },
		LeftDistrib: func(a, b, c Unit) { Eq.Refl },
		ZeroMul:     func(a Unit) { Eq.Refl },
		OfNatSucc:   func(n Nat) { Eq.Refl },
		PowZero:     func(a Unit) { Eq.Refl },
		PowSucc:     func(a Unit, n Nat) { Eq.Refl },
	},
	Neg:    Neg[Unit]{func(a Unit) { Unit{} }},
	Sub:    Sub[Unit]{func(a, b Unit) { Unit{} }},
	AddNeg: func(a Unit) { Eq.Refl },
	SubEq:  func(a, b Unit) { Eq.Refl },
}

theorem UnitSquare(a, b Unit) (a + b)^2 == a^2 + 2*a*b + b^2 { ring }

#axioms Square
#axioms Generic
