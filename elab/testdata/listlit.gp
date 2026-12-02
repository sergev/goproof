package listlit

// List literals (§5.9).

type Color inductive {
	Red
	Green
}

type Bag = List[Nat]

#eval List[Nat]{1, 2, 3}
#eval List[Nat]{}
#eval List{true, false}
#eval List{"a", "bc"}
#eval List{Color.Green, Color.Red}
#eval List[List[Nat]]{List[Nat]{1}, List[Nat]{}}
#eval Bag{4, 5}
#check List{1, 2}

theorem LitCons() (List[Nat]{1, 2}) == List.Cons(1, List.Cons(2, List.Nil)) { rfl }

func sum(xs List[Nat]) Nat {
	switch xs {
	case Nil:        0
	case Cons(x, t): x + sum(t)
	}
}

// A recursive call inside a literal.
func tri(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): sum(List[Nat]{n, tri(k)})
	}
}

#eval tri(4)
