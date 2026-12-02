package rewritematch

// Matching in rewrite and simp (§7.4): no unfolding of definitions, the
// projected value of a projection, and one equation step of a structural
// function whose arguments select it.

// A rule about p1.snd does not match p2.snd.
theorem Proj(p1, p2 Prod[Nat, Nat], e p1.snd == 0) p2.snd + p1.snd == p2.snd + 0 {
	rewrite e
}

theorem ProjTwo(x Nat, p1, p2 Prod[Nat, Nat], e p1.fst == p2.snd && p1.snd == p2.fst) (x == p1.fst || x == p1.snd) == (x == p2.snd || x == p2.fst) {
	rewrite e.left, e.right
}

// The first match is skipped when its arguments do not unify without
// unfolding: x*x is not (n + m)*k.
theorem SkipFirst(x, y Nat) x*x + (x+y)*y == x*x + (x*y+y*y) {
	rewrite Nat.RightDistrib
}

theorem SkipFirst2(w1, w2 Nat) 2*w1 + 2*w2 == 2*(w1+w2) {
	rewrite Nat.LeftDistrib
}

// unfold rewrites every call whose arguments select an equation.
func len(xs List[Nat]) Nat {
	switch xs {
	case Nil:        0
	case Cons(_, t): len(t) + 1
	}
}

theorem UnfoldAll(x, y Nat, s, t List[Nat]) len(List.Cons(x, s)) + len(List.Cons(y, t)) == len(s) + len(t) + 2 {
	unfold len
	omega
}

// A user Nat: m + Succ(n) matches by the equation of +, with ?n := n + j,
// not an unfolded internal term.
type N inductive {
	Z
	S(n N)
}

func (m N) Add(n N) N {
	switch n {
	case Z:    m
	case S(k): S(m.Add(k))
	}
}

instance NAdd Add[N] {add: N.Add}

theorem AddS(m, n N) m + N.S(n) == N.S(m+n) { rfl }

theorem AddAssoc(m, n, k N) m + n + k == m + (n+k) {
	induction k {
	case Z:        rfl
	case S(j, ih): rewrite AddS, AddS, ih
	}
}

// A non-recursive definition is not unfolded to match.
func app(xs, ys List[Nat]) List[Nat] {
	switch xs {
	case Nil:        ys
	case Cons(h, t): Cons(h, app(t, ys))
	}
}

func double(xs List[Nat]) List[Nat] { app(xs, xs) }

theorem AppNil(xs List[Nat]) app(xs, Nil) == xs {
	induction xs {
	case Nil:            rfl
	case Cons(h, t, ih): unfold app; rewrite ih
	}
}

theorem NoUnfold(xs List[Nat], h double(xs) == Nil) app(double(xs), Nil) == Nil {
	simp AppNil
	exact h
}

// A structural step on the term side: compile(Plus(a, b), c) is
// compile(a, compile(b, …)).
type E inductive {
	Num(n Nat)
	Plus(a, b E)
}

func (e E) ct(r List[Nat]) List[Nat] {
	switch e {
	case Num(n):     Cons(n, r)
	case Plus(a, b): a.ct(b.ct(r))
	}
}

theorem Step(a, b E, c List[Nat], ih forall(r List[Nat]) len(a.ct(r)) == len(r) + 1) len(E.Plus(a, b).ct(c)) == len(b.ct(c)) + 1 {
	rewrite ih
}
