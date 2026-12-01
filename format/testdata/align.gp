package align

type Vec[A Type] inductive(n Nat) {
	Nil : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

func f(n Nat) Nat {
	switch n {
	case Zero: 0
	case Succ(Succ(k)): k
	default: 1
	}
}

instance I Monoid[Nat] {
	op: add,
	opAssoc: AddAssoc,
	unit: Zero,
}

theorem C(a, b Nat) a == b {
	calc {
		a == c : h
		_ == b : g
	}
}

var (
	x Nat // first
	longname Nat // second
)
