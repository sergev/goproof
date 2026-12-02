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

// List patterns (§5.11).

type E inductive {
	Num(n Nat)
	Neg(e E)
}

func f(xs List[Nat]) Nat {
	switch xs {
	case {}:     0
	case {x}:    x
	case {x, y}: x + y
	default:     100
	}
}

#eval List[Nat]{f({}), f({5}), f({2, 3}), f({1, 1, 1})}

func g(xs List[E]) Nat {
	switch xs {
	case {Num(x), _}:     x
	case {x} | {x, _, _}: 7
	default:              0
	}
}

#eval List[Nat]{g({E.Num(4), E.Num(5)}), g({E.Num(1)}), g({})}

func h(xs, ys List[Nat]) Nat {
	switch xs, ys {
	case {a}, {b}: a + b
	case _, _:     0
	}
}

#eval h({1}, {2})

// A recursive function with list patterns, and its equations.
func last2(xs List[Nat]) Nat {
	switch xs {
	case Nil:        0
	case {x, y}:     x + y
	case Cons(_, t): last2(t)
	}
}

#eval last2({1, 2, 3, 4})
#check last2.Eq2

theorem FTwo(x, y Nat) f({x, y}) == x + y { rfl }

// The output of #eval, pasted back.
theorem PasteBack() Poly.Mk("tri", {Point.Mk(0, 0), Point.Mk(1, 0)}) == (Poly{"tri", {{0, 0}, {1, 0}}}) { rfl }
