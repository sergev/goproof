package p

// simp (§7.8).

func add(m, n Nat) Nat {
	switch n {
	case Zero:    m
	case Succ(k): Succ(add(m, k))
	}
}

@simp
theorem AddZeroL(n Nat) add(n, Zero) == n { rfl }

@simp
theorem ZeroAddL(n Nat) add(Zero, n) == n {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): exact CongrArg(Nat.Succ, ih)
	}
}

// Equations, inside applications, to a closed goal.
theorem nested(n Nat) add(add(Zero, n), Zero) == n { simp }

// Equivalences of the prelude, under the connectives.
theorem connectives(a Prop, h a) (a && True) || False {
	simp
	exact h
}

theorem bools(b Bool) and(b, true) == b && (False || True) { simp }

theorem implication(a Prop) (True -> a) -> a {
	simp
	exact func(x a) { x }
}

theorem negation(n Nat) !(add(n, Zero) == n) <-> False { simp }

// A hypothesis as a rule: an equation, and a proposition.
theorem byHyp(n, m Nat, h n == m) add(n, Zero) == m { simp h }

theorem byProp(a, b Prop, ha a, hb b) a && b { simp ha, hb }

// A definition without equations is unfolded; one with them rewrites by
// them.
func double(n Nat) Nat { n + n }

theorem unfoldDef(n Nat) double(n) == n + n { simp double }

theorem byEquations(n Nat) add(n, Succ(Zero)) == Succ(n) { simp add }

// only: the default set is not used.
theorem onlyListed(n Nat) add(Zero, n) == n && True { simp only ZeroAddL, AndTrue }

// The new target, when simp does not close it.
theorem leaves(n, m Nat, h n == m) add(n, Zero) == m {
	simp
	exact h
}

// simp at a hypothesis, which closes the goal if it becomes False.
theorem atHyp(b Bool, h and(b, true) == false) b == false {
	simp at h
	exact h
}

theorem atFalse(a Prop, h a && False) a {
	simp at h
}

// A conditional rule: its hypothesis is discharged by one in scope.
theorem conditional(f func(n Nat) Nat, hf forall(n Nat) n == 0 -> f(n) == 7, h 3 == 0) f(3) == 7 {
	simp hf
}

// A permutation rule applies only when it makes the term smaller, so
// that both sides reach the same form.
theorem permutation(a, b Nat, c forall(x, y Nat) x + y == y + x) b + a == a + b {
	simp only c
}

// Closed arithmetic, and closed decidable propositions.
theorem ground() 2 + 3*4 == 14 && !(3 < 2) { simp }

theorem groundAt(n Nat, h n == 2 + 3) n == 5 {
	simp at h
	exact h
}

// Equations between constructors: different ones are False, the same
// one is the equations of its fields.
theorem ctorNe(xs List[Nat]) List.Cons(1, xs) != List.Nil && 0 + 5 == 5 { simp }

theorem succNe(n Nat) n + 1 != 0 { simp }

theorem ctorAt(xs List[Nat], h List.Cons(1, xs) == List.Nil) False { simp at h }

theorem injAt(x, y Nat, s, t List[Nat], h List.Cons(x, s) == List.Cons(y, t)) x == y {
	simp at h
	exact h.left
}

theorem injField(xs List[Nat]) List.Cons(1, xs) != List.Cons(2, xs) { simp }

theorem injIff(xs, ys List[Nat]) (List.Cons(1, xs) == List.Cons(1, ys)) <-> xs == ys { simp }

type pair struct {
	a Nat
	b Bool
}

theorem injStruct(x, y Nat, h pair.Mk(x, true) == pair.Mk(y, true)) x == y {
	simp at h
	exact h
}

// A proof field may depend on an earlier field.
type pos struct {
	n Nat
	h n > 0
}

theorem injDep(m, n Nat, hm m > 0, hn n > 0) pos.Mk(m, hm) == pos.Mk(n, hn) <-> m == n { simp }

// A @simp theorem is checked before the declarations that do not precede
// it by use, so simp sees it wherever it runs (§6.10).
func twice(n Nat) Nat { n + n }

theorem UsesLater(n Nat) twice(n) == 2 * n { simp; omega }

@simp
theorem TwiceDef(n Nat) twice(n) == n + n { rfl }

// Equivalences with True and False.
theorem IffTrueFalse(p Prop, hp p) (p <-> True) && ((1 == 2) <-> False) { simp hp }
