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

func (n Nat) Fact() Nat {
	switch n {
	case Zero:    1
	case Succ(k): k.Fact() * (k + 1)
	}
}

type Tree inductive {
	Node(label Nat, kids List[Tree])
}
