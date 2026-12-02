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

// The type left out, where it is expected.

type Point struct {
	x, y Nat
}

type Poly struct {
	name    String
	corners List[Point]
}

func small() List[Nat] { {1, 2} }
func none() List[Nat] { {} }
func grid() List[List[Nat]] { {{1, 2}, {}, {3}} }
func pick(b Bool) List[Nat] { if b { {1} } else { {2, 3} } }

func gen(n Nat) List[Nat] {
	switch n {
	case Zero:    {}
	case Succ(k): {n, n}
	}
}

func id[A Type](x A) A { x }

#eval sum({7, 8, 9})
#eval pick(false)
#eval grid()
#eval gen(2)
#eval Poly{"tri", {{0, 0}, {1, 0}, {0, 1}}}
#eval List[Point]{{1, 2}, Point{3, 4}}
#eval id[List[Nat]]({5})

theorem Ex() exists(xs List[Nat]) sum(xs) == 2 {
	exists {1, 1}
}
