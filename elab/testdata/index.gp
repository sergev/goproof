package p

// Index notation through Index (§5.6).

func get[A Type](xs List[A], i Nat, d A) A {
	switch xs, i {
	case Nil, _:              d
	case Cons(x, _), Zero:    x
	case Cons(_, t), Succ(k): get(t, k, d)
	}
}

instance NatListIndex Index[List[Nat], Nat, Nat] {index: func(xs List[Nat], i Nat) { get(xs, i, 0) }}

func xs() List[Nat] { List.Cons(5, List.Cons(7, List.Nil)) }

#eval xs()[1]
#eval xs()[3]
#check xs()[0]

// A function of Nat, indexed by Bool.
type Pair struct {
	a, b Nat
}

instance PairIndex Index[Pair, Bool, Nat] {index: func(p Pair, i Bool) { Bool.Rec[motive: func(_ Bool) { Nat }](p.b, p.a, i) }}

#eval Pair{1, 2}[true]

theorem first(p Pair) p[true] == p.a { rfl }
