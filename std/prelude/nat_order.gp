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

theorem (a Nat) GeOfNotLe(b Nat, h Not(a <= b)) b <= a {
	exact switch a.LeTotal(b) {
	case Inl(x): switch h(x) {}
	case Inr(y): y
	}
}

// The larger and the smaller of two numbers.
func (a Nat) Max(b Nat) Nat { if a <= b { b } else { a } }

func (a Nat) Min(b Nat) Nat { if a <= b { a } else { b } }

theorem (a Nat) LeMaxLeft(b Nat) a <= a.Max(b) {
	exact IteCases(func(x Nat) { a <= x }, _, b, a, func(h a <= b) { h }, func(_ Not(a <= b)) { a.LeRefl() })
}

theorem (a Nat) LeMaxRight(b Nat) b <= a.Max(b) {
	exact IteCases(func(x Nat) { b <= x }, _, b, a, func(_ a <= b) { b.LeRefl() }, func(h Not(a <= b)) { a.GeOfNotLe(b, h) })
}

theorem (a Nat) MaxLe(b, c Nat, h1 a <= c, h2 b <= c) a.Max(b) <= c {
	exact IteCases(func(x Nat) { x <= c }, _, b, a, func(_ a <= b) { h2 }, func(_ Not(a <= b)) { h1 })
}

theorem (a Nat) MinLeLeft(b Nat) a.Min(b) <= a {
	exact IteCases(func(x Nat) { x <= a }, _, a, b, func(_ a <= b) { a.LeRefl() }, func(h Not(a <= b)) { a.GeOfNotLe(b, h) })
}

theorem (a Nat) MinLeRight(b Nat) a.Min(b) <= b {
	exact IteCases(func(x Nat) { x <= b }, _, a, b, func(h a <= b) { h }, func(_ Not(a <= b)) { b.LeRefl() })
}

theorem (a Nat) LeMin(b, c Nat, h1 c <= a, h2 c <= b) c <= a.Min(b) {
	exact IteCases(func(x Nat) { c <= x }, _, a, b, func(_ a <= b) { h1 }, func(_ Not(a <= b)) { h2 })
}
