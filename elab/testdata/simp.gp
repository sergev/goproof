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
