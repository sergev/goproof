// Theorem Proving in Lean 4, "Induction and Recursion": pattern matching
// and structural recursion.
package recursion

// Pattern matching.

func Sub1(n Nat) Nat {
	switch n {
	case Zero:    Zero
	case Succ(x): x
	}
}

func IsZero(n Nat) Bool {
	switch n {
	case Zero:    true
	case Succ(_): false
	}
}

theorem Sub1Zero() Sub1(0) == 0 { rfl }
theorem Sub1Succ(x Nat) Sub1(Nat.Succ(x)) == x { rfl }
theorem IsZeroZero() IsZero(0) == true { rfl }
theorem IsZeroSucc(x Nat) IsZero(Nat.Succ(x)) == false { rfl }
theorem Sub1Seven() Sub1(7) == 6 { rfl }
theorem IsZeroPlus3(x Nat) IsZero(x + 3) == false { rfl }

var [A, B Type]

func Swap(p Prod[A, B]) Prod[B, A] {
	switch p {
	case {a, b}: {b, a}
	}
}

func FooPair(p Prod[Nat, Nat]) Nat {
	switch p {
	case {m, n}: m + n
	}
}

theorem NotNotBool(b Bool) not(not(b)) == b {
	exact switch b {
	case true:  Eq.Refl
	case false: Eq.Refl
	}
}

// Matching on proofs: a theorem body may be a switch.
theorem AndSwapMatch(p, q Prop, h p && q) q && p {
	exact switch h {
	case {h1, h2}: And{h2, h1}
	}
}

theorem OrSwapMatch(p, q Prop, h p || q) q || p {
	exact switch h {
	case Inl(hp): Or.Inr(hp)
	case Inr(hq): Or.Inl(hq)
	}
}

func Sub2(n Nat) Nat {
	switch n {
	case 0:     0
	case 1:     0
	case x + 2: x
	}
}

theorem Sub2Zero() Sub2(0) == 0 { rfl }
theorem Sub2One() Sub2(1) == 0 { rfl }
theorem Sub2Plus2(x Nat) Sub2(x + 2) == x { rfl }
theorem Sub2Five() Sub2(5) == 3 { rfl }

// Nested patterns, on a proof.
theorem ExistsOrSplit(p, q func(A) Prop, h exists(x A) p(x) || q(x)) (exists(x A) p(x)) || (exists(x A) q(x)) {
	exact switch h {
	case Intro(x, Inl(px)): Or.Inl(Exists.Intro(x, px))
	case Intro(x, Inr(qx)): Or.Inr(Exists.Intro(x, qx))
	}
}

// Several arguments.

func Foo(m, n Nat) Nat {
	switch m, n {
	case 0, _:         0
	case m + 1, 0:     1
	case m + 1, n + 1: 2
	}
}

func Bar(xs, ys List[Nat]) Nat {
	switch xs, ys {
	case Nil, Nil:               0
	case Cons(a, _), Nil:        a
	case Nil, Cons(b, _):        b
	case Cons(a, _), Cons(b, _): a + b
	}
}

func And2(a, b Bool) Bool {
	switch a, b {
	case true, x:  x
	case false, _: false
	}
}

func Cond(c Bool, x, y A) A {
	switch c {
	case true:  x
	case false: y
	}
}

func Tail1(xs List[A]) List[A] {
	switch xs {
	case Nil:        Nil
	case Cons(_, t): t
	}
}

// Wildcards and overlapping patterns: the first matching case wins.

func Foo2(m, n Nat) Nat {
	switch m, n {
	case 0, _: 0
	case _, 0: 1
	default:   2
	}
}

theorem Foo2a() Foo2(0, 0) == 0 { rfl }
theorem Foo2b(n Nat) Foo2(0, n+1) == 0 { rfl }
theorem Foo2c(m Nat) Foo2(m+1, 0) == 1 { rfl }
theorem Foo2d(m, n Nat) Foo2(m+1, n+1) == 2 { rfl }

type Option[T Type] inductive {
	None
	Some(a T)
}

func F2(m, n Nat) Option[Nat] {
	switch m, n {
	case 0, _: Option.Some(1)
	case _, 0: Option.Some(2)
	default:   Option.None
	}
}

theorem F2d(a, b Nat) F2(a+1, b+1) == Option.None { rfl }

func Bar3(n Nat, xs List[Nat], c Bool) Nat {
	switch n, xs, c {
	case 0, _, false:          0
	case 0, Cons(b, _), _:     b
	case 0, Nil, true:         7
	case a + 1, Nil, false:    a
	case a + 1, Nil, true:     a + 1
	case a + 1, Cons(b, _), _: a + b
	}
}

// Structural recursion and induction.

func add(m, n Nat) Nat {
	switch n {
	case Zero:    m
	case Succ(k): Nat.Succ(add(m, k))
	}
}

theorem AddZero(m Nat) add(m, Zero) == m { rfl }
theorem AddSucc(m, n Nat) add(m, Nat.Succ(n)) == Nat.Succ(add(m, n)) { rfl }

// A recursive theorem: its proof is a recursive function.
theorem ZeroAdd(n Nat) add(Zero, n) == n {
	exact switch n {
	case Zero:    Eq.Refl
	case Succ(k): CongrArg(Nat.Succ, ZeroAdd(k))
	}
}

func mul(n, m Nat) Nat {
	switch m {
	case Zero:    Zero
	case Succ(k): add(mul(n, k), n)
	}
}

func Fib(n Nat) Nat {
	switch n {
	case 0:     1
	case 1:     1
	case n + 2: Fib(n + 1) + Fib(n)
	}
}

theorem Fib0() Fib(0) == 1 { rfl }
theorem Fib1() Fib(1) == 1 { rfl }
theorem FibSucc(n Nat) Fib(n + 2) == Fib(n+1) + Fib(n) { rfl }
theorem Fib7() Fib(7) == 21 { rfl }

// The book's local loop is a function of its own.
func FibLoop(n Nat) Prod[Nat, Nat] {
	switch n {
	case 0:     {0, 1}
	case n + 1: p := FibLoop(n); {p.snd, p.fst + p.snd}
	}
}

func FibFast(n Nat) Nat { FibLoop(n).snd }

// The kernel does not share the values that BRecOn stores, so Fib takes
// time exponential in n: the book's #reduce fib 50 does not finish.
#reduce Fib(20) // 10946

#eval FibFast(100) // 573147844013817084101

func Append(xs, ys List[A]) List[A] {
	switch xs {
	case Nil:        ys
	case Cons(a, t): Cons(a, Append(t, ys))
	}
}

theorem AppendExample() Append(List[Nat]{1, 2, 3}, {4, 5}) == {1, 2, 3, 4, 5} { rfl }

func ListAdd[_ Add[A]](xs, ys List[A]) List[A] {
	switch xs, ys {
	case Nil, _:                 Nil
	case _, Nil:                 Nil
	case Cons(a, s), Cons(b, t): Cons(a+b, ListAdd(s, t))
	}
}

#eval ListAdd(List[Nat]{1, 2, 3}, {4, 5, 6, 6, 9, 10}) // {5, 7, 9}

// replicate with an accumulator, and its length.

func ReplicateLoop(a A, n Nat, xs List[A]) List[A] {
	switch n {
	case 0:     xs
	case n + 1: ReplicateLoop(a, n, Cons(a, xs))
	}
}

func Replicate(n Nat, a A) List[A] { ReplicateLoop(a, n, Nil) }

func Length(xs List[A]) Nat {
	switch xs {
	case Nil:        0
	case Cons(_, t): Length(t) + 1
	}
}

theorem LengthReplicateLoop(a A, n Nat, xs List[A]) Length(ReplicateLoop(a, n, xs)) == n + Length(xs) {
	induction n generalizing xs {
	case Zero: unfold ReplicateLoop; omega
	case Succ(k, ih):
		unfold ReplicateLoop
		rewrite ih
		show k + (Length(xs)+1) == k + 1 + Length(xs)
		omega
	}
}

theorem LengthReplicate(n Nat, a A) Length(Replicate(n, a)) == n {
	exact LengthReplicateLoop(a, n, Nil)
}

// Match expressions.

func IsNotZero(m Nat) Bool {
	switch m {
	case 0:     false
	case _ + 1: true
	}
}

func Filter(p func(A) Bool, xs List[A]) List[A] {
	switch xs {
	case Nil: Nil
	case Cons(a, as):
		switch p(a) {
		case true:  Cons(a, Filter(p, as))
		case false: Filter(p, as)
		}
	}
}

theorem FilterExample() Filter(IsNotZero, {1, 0, 0, 3, 0}) == {1, 3} { rfl }

func Foo3(n Nat, b, c Bool) Nat {
	5 + switch n - 5, and(b, c) {
	case 0, true:      0
	case m + 1, true:  m + 7
	case 0, false:     5
	case m + 1, false: m + 3
	}
}

theorem Foo3Example() Foo3(7, true, false) == 9 { rfl }

theorem ExistsPair(p, q func(Nat) Prop) (exists(x Nat) p(x)) -> (exists(y Nat) q(y)) -> exists(x, y Nat) p(x) && q(y) {
	intro {x, px}, {y, qy}
	exact {x, y, px, qy}
}
