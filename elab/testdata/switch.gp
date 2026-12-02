package p

// Switch on simple types (§5.11).

func pred(n Nat) Nat {
	switch n {
	case Zero:    Zero
	case Succ(k): k
	}
}

func not2(b Bool) Bool {
	switch b {
	case true:  false
	case false: true
	}
}

// Several values at once, with a default case.
func beqZero(m, n Nat) Bool {
	switch m, n {
	case Zero, Zero:       true
	case Succ(i), Succ(j): true
	default:               false
	}
}

// Alternatives.
func small(n Nat) Bool {
	switch n {
	case Zero | Succ(Zero): true
	default:                false
	}
}

func lastOfShort(xs List[Nat]) Nat {
	switch xs {
	case Cons(x, Nil) | Cons(_, Cons(x, Nil)): x
	default:                                   0
	}
}

// Nested patterns.
func len2(xs List[Nat]) Nat {
	switch xs {
	case Nil:                 0
	case Cons(_, Nil):        1
	case Cons(_, Cons(_, _)): 2
	}
}

// Qualified constructors.
func isNil(xs List[Nat]) Bool {
	switch xs {
	case List.Nil:        true
	case List.Cons(_, _): false
	}
}

// Structures, with anonymous patterns; the last one takes the rest.
type Point struct {
	x, y Nat
}

func swap(p Point) Point {
	switch p {
	case {a, b}: {b, a}
	}
}

type Triple struct {
	a Nat
	b Prod[Nat, Nat]
}

func sum3(t Triple) Nat {
	switch t {
	case {a, b, c}: a + b + c
	}
}

// Dependent pairs: the type of the second pattern depends on the first.
func second(s Sigma[Nat, func(n Nat) { Nat }]) Nat {
	switch s {
	case {_, b}: b
	}
}

// A scrutinee that is not a variable is matched as a value.
func pred2(x Nat) Nat {
	switch pred(x) {
	case Zero:    0
	case Succ(k): k
	}
}

// The goal mentions n: each case proves it for its pattern.
theorem ZeroOrSucc(n Nat) n == 0 || exists(k Nat) n == Nat.Succ(k) {
	exact switch n {
	case Zero:    Or.Inl(Eq.Refl)
	case Succ(k): Or.Inr(Exists.Intro(k, Eq.Refl))
	}
}

// A switch on a proof into a proposition.
theorem OrComm(p, q Prop, h p || q) q || p {
	exact switch h {
	case Inl(hp): Or.Inr(hp)
	case Inr(hq): Or.Inl(hq)
	}
}

// h depends on n, so it is generalized: in each case it is about the
// pattern.
func nonzero(n Nat, h n == 0 -> False) Nat {
	switch n {
	case Zero:    False.Rec[motive: func(f False) { Nat }](h(Eq.Refl))
	case Succ(k): k
	}
}

#reduce pred(5)
#reduce not2(true)
#reduce beqZero(0, 0)
#reduce beqZero(0, 3)
#reduce beqZero(2, 3)
#reduce small(1)
#reduce small(2)
#reduce lastOfShort(List.Cons(1, List.Cons(2, List.Nil)))
#reduce len2(List.Cons(1, List.Cons(2, List.Cons(3, List.Nil))))
#reduce isNil(List.Nil)
#reduce swap({1, 2})
#reduce sum3({1, {2, 3}})
#reduce second({1, 7})
#reduce pred2(5)
#reduce nonzero(3, func(h 3 == 0) { Nat.NoConfusion(h) })
#print pred

// Literal and n + k patterns (§5.11).
func even2(n Nat) Bool {
	switch n {
	case 0:     true
	case 1:     false
	case k + 2: not2(small(k))
	}
}

func classify(c Char) Nat {
	switch c {
	case 'a': 1
	case 'b': 2
	default:  0
	}
}

func greet(s String) Nat {
	switch s {
	case "hi":    1
	case "hello": 2
	default:      0
	}
}

#reduce even2(0)
#reduce even2(1)
#reduce even2(3)
#reduce classify('b')
#reduce classify('z')
#reduce greet("hello")
#reduce greet("hi!")

// A switch with no cases on a type without constructors.
type void inductive {
}

theorem noCasesFalse(h False) 1 == 2 { exact switch h {} }

func absurd[A Type](v void) A { switch v {} }

func noCasesSecond(n Nat, h False) Nat { switch n, h {} }
