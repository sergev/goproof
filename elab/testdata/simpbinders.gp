package p

// simp under binders (§7.8): forall and exists with no axiom, function
// literals through Funext.

func mem[A Type](a A, xs List[A]) Prop {
	switch xs {
	case Nil:        False
	case Cons(x, t): a == x || mem(a, t)
	}
}

func mapL[A, B Type](f func(A) B, xs List[A]) List[B] {
	switch xs {
	case Nil:        List.Nil
	case Cons(x, t): List.Cons(f(x), mapL(f, t))
	}
}

@simp
theorem MapId[A Type](xs List[A]) mapL(func(x A) { x }, xs) == xs {
	induction xs {
	case Nil:           rfl
	case Cons(x, t, ih): simp mapL, ih
	}
}

// The M15 gap: a quantifier whose body becomes False.
theorem NoneMem[A Type](p func(A) Prop) !(exists(a A) mem(a, List.Nil[A]) && p(a)) { simp mem }

theorem AllZero() forall(n Nat) n + 0 == n { simp }

// A function literal: 0 + n is not n by computation.
theorem MapZero(xs List[Nat]) mapL(func(n Nat) { 0 + n }, xs) == xs { simp }

// The antecedent serves the conditional rules of the consequent.
theorem Cond(f func(Nat) Nat, h forall(n Nat) n > 0 -> f(n) == 1) forall(n Nat) n > 0 -> (if n > 0 { f(n) } else { 0 }) == 1 {
	simp
	exact h
}

// A head rule takes the branch of a dependent if before its function
// literals are rewritten, so no axiom is needed.
theorem Branch(n Nat, h n > 0) (if hh := n > 0 { n + 0 } else { 0 }) == n { simp h }

// A binder that shadows a hypothesis.
theorem Shadow(n Nat, h n == 2) forall(h Nat) h + n == h + 2 { simp h }

#axioms NoneMem
#axioms AllZero
#axioms MapZero
#axioms Cond
#axioms Branch
#axioms Shadow
