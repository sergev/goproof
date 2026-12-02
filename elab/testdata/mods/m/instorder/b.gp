package instorder

type MyNat inductive {
	Zero
	Succ(n MyNat)
}

func (m MyNat) Add(n MyNat) MyNat {
	switch n {
	case Zero:    m
	case Succ(k): Succ(m.Add(k))
	}
}

instance MyNatAdd Add[MyNat] {add: MyNat.Add}

#eval MyNat.Succ(Succ(Zero)) * MyNat.Succ(Succ(Zero))
