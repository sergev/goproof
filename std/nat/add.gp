// Package nat proves facts about the natural numbers.
package nat

// Addition (§5.7) recurses on its second argument.
@simp
theorem (n Nat) AddZero() n + 0 == n { rfl }

theorem (n Nat) AddSucc(m Nat) n + Nat.Succ(m) == Nat.Succ(n+m) { rfl }

@simp
theorem (n Nat) ZeroAdd() 0 + n == n {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		show Nat.Succ(0 + k) == Nat.Succ(k)
		rewrite ih
	}
}

theorem (n Nat) SuccAdd(m Nat) Nat.Succ(n) + m == Nat.Succ(n+m) {
	induction m {
	case Zero: rfl
	case Succ(k, ih):
		show Nat.Succ(Nat.Succ(n) + k) == Nat.Succ(Nat.Succ(n+k))
		rewrite ih
	}
}

theorem (n Nat) AddComm(m Nat) n + m == m + n {
	induction m {
	case Zero:
		show n == 0 + n
		rewrite n.ZeroAdd()
	case Succ(k, ih):
		show Nat.Succ(n + k) == Nat.Succ(k) + n
		rewrite k.SuccAdd(n), ih
	}
}

theorem (n Nat) AddAssoc(m, k Nat) n + m + k == n + (m+k) {
	induction k {
	case Zero: rfl
	case Succ(j, ih):
		show Nat.Succ(n + m + j) == Nat.Succ(n+(m+j))
		rewrite ih
	}
}

theorem (n Nat) AddOne() n + 1 == Nat.Succ(n) { rfl }

theorem (n Nat) OneAdd() 1 + n == Nat.Succ(n) {
	rewrite Nat.AddComm
}

theorem (n Nat) AddLeftComm(m, k Nat) n + (m+k) == m + (n+k) {
	rewrite <-n.AddAssoc(m, k), n.AddComm(m), m.AddAssoc(n, k)
}

theorem (n Nat) AddRightComm(m, k Nat) n + m + k == n + k + m {
	rewrite n.AddAssoc(m, k), m.AddComm(k), <-n.AddAssoc(k, m)
}

// Cancellation.
theorem (n Nat) SuccInj(m Nat, h Nat.Succ(n) == Nat.Succ(m)) n == m {
	exact Nat.NoConfusion(h, func(e n == m) { e })
}

theorem (n Nat) AddRightCancel(m, k Nat, h n + k == m + k) n == m {
	induction k {
	case Zero:        exact h
	case Succ(j, ih): exact ih((n + j).SuccInj(m+j, h))
	}
}

theorem (k Nat) AddLeftCancel(n, m Nat, h k + n == k + m) n == m {
	rewrite k.AddComm(n), k.AddComm(m) at h
	exact n.AddRightCancel(m, k, h)
}

theorem (n Nat) AddEqZero(m Nat, h n + m == 0) n == 0 {
	cases m {
	case Zero:    exact h
	case Succ(k): contradiction
	}
}
