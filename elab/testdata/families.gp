package p

// Switch on inductive families (§5.11).

type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

var (
	[A Type]
	[n, m Nat]
)

// The index n + 1 is not a variable: each case solves an equation for
// it. Nil is impossible, so one case covers every value.
func (v Vec[A](n + 1)) head() A {
	switch v {
	case Cons(x, _): x
	}
}

func (v Vec[A](n + 1)) tail() Vec[A](n) {
	switch v {
	case Cons(_, t): t
	}
}

func (v Vec[A](n + 2)) second() A {
	switch v {
	case Cons(_, Cons(y, _)): y
	}
}

// The index n is a variable: the cases see it replaced, 0 for Nil and
// k + 1 for Cons.
func (xs Vec[A](n)) appendOne(x A) Vec[A](n + 1) {
	switch xs {
	case Nil:        Cons(x, Nil)
	case Cons(y, t): Cons(y, Cons(x, t))
	}
}

func (xs Vec[A](n)) firstOr(d A) A {
	switch xs {
	case Nil:        d
	case Cons(x, _): x
	}
}

// Implicit fields in brackets.
func (xs Vec[A](n)) prevLength() Nat {
	switch xs {
	case Nil:           0
	case Cons[k](_, _): k
	}
}

// A variable matches any vector; the case sees its length.
func (xs Vec[A](n)) same() Vec[A](n) {
	switch xs {
	case Cons(y, t): Cons(y, t)
	case v:          v
	}
}

// h mentions the index n: it is generalized, so for Nil it says 0 > 0.
func (xs Vec[A](n)) first(h n > 0) A {
	switch xs {
	case Nil:        False.Rec[motive: func(f False) { A }](Bool.NoConfusion(h))
	case Cons(x, _): x
	}
}

type Even inductive(n Nat) Prop {
	Zero            : Even(0)
	Step(h Even(n)) : Even(n + 2)
}

theorem EvenPred(h Even(n + 2)) Even(n) {
	exact switch h {
	case Step(k): k
	}
}

// No case: no constructor builds Even(1).
theorem NotEvenOne(h Even(1)) False {
	exact switch h {
	}
}

// Switch on an equation generalizes its right side.
theorem Symm[a, b A](h a == b) b == a {
	exact switch h {
	case Refl: Eq.Refl
	}
}

#reduce Vec.Cons(5, Vec.Cons(6, Vec.Nil)).head()
#reduce Vec.Cons(5, Vec.Cons(6, Vec.Nil)).tail()
#reduce Vec.Cons(5, Vec.Cons(6, Vec.Nil)).second()
#reduce Vec.Cons(5, Vec.Nil).appendOne(7)
#reduce Vec.Nil[A: Nat].firstOr(3)
#reduce Vec.Cons(5, Vec.Cons(6, Vec.Nil)).prevLength()
#reduce Vec.Cons(5, Vec.Nil).same()
#reduce Vec.Cons(4, Vec.Nil).first(Eq.Refl)

// §5.11: the result depends on the scrutinee, whose indices are not
// variables. The motive keeps v, with an HEq that each case solves.
theorem Eta(v Vec[A](n + 1)) v == Vec.Cons(v.head(), v.tail()) {
	exact switch v {
	case Cons(x, t): Eq.Refl
	}
}

theorem Self(v Vec[A](n + 1)) v == v {
	exact switch v {
	case Cons(_, _): Eq.Refl
	}
}

// Nested constructor patterns determine the indices of inner fields.
func (v Vec[A](n + 2)) swap() Vec[A](n + 2) {
	switch v {
	case Cons(x, Cons(y, t)): Vec.Cons(y, Vec.Cons(x, t))
	}
}

theorem SwapSwap(v Vec[A](n + 2)) v.swap().swap() == v {
	exact switch v {
	case Cons(x, Cons(y, t)): Eq.Refl
	}
}

#eval Vec.Cons(1, Vec.Cons(2, Vec.Nil)).swap()

// A case's goal sees the solutions of the index equations: here a and x
// are made one.
type In[a Nat] inductive(xs List[Nat]) Prop {
	Here(r List[Nat]) : In[a](List.Cons(a, r))
}

theorem HereEq(a, x Nat, r List[Nat], h In[a](List.Cons(x, r))) a == x {
	exact switch h {
	case Here(_): Eq.Refl
	}
}

theorem HereEqCases(a, x Nat, r List[Nat], h In[a](List.Cons(x, r))) x == a {
	cases h {
	case Here(_): rfl
	}
}

func app(xs, ys List[Nat]) List[Nat] {
	switch xs {
	case Nil:        ys
	case Cons(x, r): List.Cons(x, app(r, ys))
	}
}

// The index computes to a constructor first.
theorem HereApp(a, x Nat, r, ys List[Nat], h In[a](app(List.Cons(x, r), ys))) a == x {
	exact switch h {
	case Here(_): Eq.Refl
	}
}
