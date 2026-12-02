package exprs

func ops() Prop { a + b*c == d && !e || f -> g <-> h }

func pow() Nat { -x^2^y }

func types[u Level](f func(n Nat) Vec[A](n)) Sort(max(u, 1) + 1) { f }

func quants() Prop { forall[A Type](x A) exists(y, z A) x == y }

func lits() Nat { f(0xFF, 'a', "s", `r`, sorry, _) }

func comp() Point { Point{x: 1, y: {2, 3}} }

func lam() Nat { func(x) { x }(xs.length[Nat]()) }

func blocks(n Nat) Nat {
	m, k := n, n
	var j Nat = m
	if h := j == 0 { 1 } else if j == 1 { 2 } else { 3 }
}

func sw(n Nat) Nat {
	switch n, m {
	case Zero, _ | _, Zero: 0
	case Cons[k](x, {a, b}), n + 1: x
	default: proof { rfl }
	}
}

// Composite literals in if and switch headers.
func litIf(p Point) Nat { if p == Point{0, 0} { 0 } else { 1 } }

func litIfAnon(xs List[Nat]) Nat { if xs == {} { 0 } else { 1 } + 1 }

func litSwitch(n Nat) Nat {
	switch Point{n, 1}, List[Nat]{} {
	case {x, _}, {}: x
	}
}

func litEmpty(h False) Nat { switch h {} }
