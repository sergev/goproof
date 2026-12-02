package prelude

// The order (§5.7): n <= m is Nat.Ble(n, m) == true, and n < m is
// n + 1 <= m. The prelude has LeRefl, LeStep, LeTrans, LtSuccSelf, and
// LtSucc.

theorem (n Nat) ZeroLe() 0 <= n { rfl }

theorem (n Nat) SuccLeSucc(m Nat, h n <= m) n + 1 <= m + 1 { exact h }

theorem (n Nat) LeOfSuccLeSucc(m Nat, h n + 1 <= m + 1) n <= m { exact h }

theorem (n Nat) NotSuccLeZero(h n + 1 <= 0) False { contradiction }

theorem (n Nat) LeZero(h n <= 0) n == 0 {
	cases n {
	case Zero:    rfl
	case Succ(k): contradiction
	}
}

theorem (n Nat) LeAntisymm(m Nat, h1 n <= m, h2 m <= n) n == m {
	exact switch n, m {
	case Zero, Zero:       Eq.Refl
	case Zero, Succ(_):    Bool.NoConfusion(h2)
	case Succ(_), Zero:    Bool.NoConfusion(h1)
	case Succ(a), Succ(b): a.CongrSucc(b, a.LeAntisymm(b, h1, h2))
	}
}

theorem (n Nat) LeTotal(m Nat) n <= m || m <= n {
	exact switch n, m {
	case Zero, _:          Or.Inl(Eq.Refl)
	case Succ(_), Zero:    Or.Inr(Eq.Refl)
	case Succ(a), Succ(b): a.LeTotal(b)
	}
}

theorem (n Nat) LeOfEq(m Nat, h n == m) n <= m {
	rewrite h
	exact m.LeRefl()
}

theorem (n Nat) LeOfLt(m Nat, h n < m) n <= m {
	exact n.LeTrans(n+1, m, n.LeStep(n, n.LeRefl()), h)
}

theorem (n Nat) LtIrrefl(h n < n) False {
	induction n {
	case Zero:        contradiction
	case Succ(k, ih): exact ih(h)
	}
}

theorem (n Nat) LtTrans(m, k Nat, h1 n < m, h2 m < k) n < k {
	calc {
		n < m : h1
		_ < k : h2
	}
}

theorem (n Nat) LtOfLtOfLe(m, k Nat, h1 n < m, h2 m <= k) n < k {
	calc {
		n < m  : h1
		_ <= k : h2
	}
}

theorem (n Nat) LtOfLeOfLt(m, k Nat, h1 n <= m, h2 m < k) n < k {
	calc {
		n <= m : h1
		_ < k  : h2
	}
}

theorem (n Nat) LtOrGe(m Nat) n < m || m <= n {
	exact switch n, m {
	case _, Zero:          Or.Inr(Eq.Refl)
	case Zero, Succ(_):    Or.Inl(Eq.Refl)
	case Succ(a), Succ(b): a.LtOrGe(b)
	}
}

// Addition is monotone.
theorem (n Nat) LeAddRight(m Nat) n <= n + m {
	induction m {
	case Zero:        exact n.LeRefl()
	case Succ(k, ih): exact n.LeStep(n+k, ih)
	}
}

theorem (n Nat) LeAddLeft(m Nat) n <= m + n {
	rewrite m.AddComm(n)
	exact n.LeAddRight(m)
}

theorem (k Nat) AddLeAddLeft(n, m Nat, h n <= m) k + n <= k + m {
	induction k {
	case Zero:
		rewrite n.ZeroAdd(), m.ZeroAdd()
		exact h
	case Succ(j, ih):
		rewrite j.SuccAdd(n), j.SuccAdd(m)
		exact ih
	}
}

theorem (k Nat) AddLeAddRight(n, m Nat, h n <= m) n + k <= m + k {
	rewrite n.AddComm(k), m.AddComm(k)
	exact k.AddLeAddLeft(n, m, h)
}

// n <= m when m is n plus something, and conversely.
theorem (n Nat) LeOfAddEq(k, m Nat, h n + k == m) n <= m {
	rewrite <-h
	exact n.LeAddRight(k)
}

theorem (n Nat) ExistsOfLe(m Nat, h n <= m) exists(k Nat) n + k == m {
	exact switch n, m {
	case Zero, j:       Exists.Intro(j, j.ZeroAdd())
	case Succ(_), Zero: Bool.NoConfusion(h)
	case Succ(a), Succ(b):
		switch a.ExistsOfLe(b, h) {
		case Intro(k, e): Exists.Intro(
				k,
				proof {
					rewrite a.SuccAdd(k), e
				},
			)
		}
	}
}
