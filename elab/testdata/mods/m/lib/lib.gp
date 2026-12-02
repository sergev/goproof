package lib

func Double(n Nat) Nat { helper(n) + n }

func helper(n Nat) Nat { n }

type Color inductive {
	Red
	Green
	hidden
}

theorem DoubleTwo() Double(2) == 4 { rfl }

func (n Nat) Triple() Nat { n + n + n }
