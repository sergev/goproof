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

func id[u Level, A Sort(u)](x A) A { x }

type ULift[u, v Level] struct Type(max(u, v)) {
	down Sort(u)
}

#check id[u: 1](Nat)
#check ULift[v: 2](Prop)

var (
	[w Level]
	x Nat // first
	longname Nat // second
)

// An empty switch stays on one line.
theorem NoCases(h False) 1 == 2 { exact switch h  {} }

theorem NoCases2(h False) 1 == 2 {
	cases h {
	}
}
