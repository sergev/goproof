package nat

// Subtraction (§5.7) is truncated: n - Succ(k) is the predecessor of
// n - k.
theorem (n Nat) SubZero() n - 0 == n { rfl }

theorem (n Nat) SuccSubSucc(m Nat) (n + 1) - (m+1) == n - m {
	induction m {
	case Zero: rfl
	case Succ(k, ih):
		show Nat.Pred((n + 1) - (k + 1)) == Nat.Pred(n-k)
		rewrite ih
	}
}

theorem (n Nat) SubSelf() n - n == 0 {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		rewrite k.SuccSubSucc(k), ih
	}
}

theorem (n Nat) ZeroSub() 0 - n == 0 {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		show Nat.Pred(0 - k) == 0
		rewrite ih
	}
}

theorem (n Nat) AddSub(m Nat) (n + m) - m == n {
	induction m {
	case Zero: rfl
	case Succ(k, ih):
		show (n + k + 1) - (k+1) == n
		rewrite (n + k).SuccSubSucc(k), ih
	}
}

theorem (n Nat) SubAddCancel(m Nat, h m <= n) n - m + m == n {
	cases m.ExistsOfLe(n, h) {
	case Intro(k, e):
		rewrite <-e, m.AddComm(k), k.AddSub(m)
	}
}

theorem (n Nat) SubLe(m Nat) n - m <= n {
	induction m {
	case Zero: exact n.LeRefl()
	case Succ(k, ih):
		show Nat.Pred(n - k) <= n
		revert ih
		cases n - k {
		case Zero:
			intro _
			rfl
		case Succ(j):
			intro h
			exact j.LeTrans(j+1, n, j.LeStep(j, j.LeRefl()), h)
		}
	}
}

// Division and remainder, by repeated subtraction (§5.7).
theorem (f Nat) ModAuxOne(m Nat, h m <= f) Nat.ModAux(f+1, m, 1) == 0 {
	induction f generalizing m {
	case Zero:
		rewrite m.LeZero(h)
	case Succ(g, ih):
		cases m {
		case Zero: rfl
		case Succ(j):
			show Nat.ModAux(g+1, j, 1) == 0
			exact ih(j, h)
		}
	}
}

theorem (n Nat) ModOne() n % 1 == 0 { exact n.ModAuxOne(n, n.LeRefl()) }

theorem (f Nat) DivAuxOne(m Nat, h m <= f) Nat.DivAux(f+1, m, 1) == m {
	induction f generalizing m {
	case Zero:
		rewrite m.LeZero(h)
	case Succ(g, ih):
		cases m {
		case Zero: rfl
		case Succ(j):
			show Nat.DivAux(g+1, j, 1) + 1 == j + 1
			rewrite ih(j, h)
		}
	}
}

theorem (n Nat) DivOne() n / 1 == n { exact n.DivAuxOne(n, n.LeRefl()) }

theorem (n Nat) ZeroDiv() 0 / n == 0 {
	cases n {
	case Zero:    rfl
	case Succ(k): rfl
	}
}

theorem (n Nat) ZeroMod() 0 % n == 0 {
	cases n {
	case Zero:    rfl
	case Succ(k): rfl
	}
}

// Decidable equality: Nat.Beq decides n == m.
theorem (n Nat) BeqRefl() Nat.Beq(n, n) == true {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): exact ih
	}
}

theorem (n Nat) EqOfBeq(m Nat, h Nat.Beq(n, m) == true) n == m {
	exact switch n, m {
	case Zero, Zero:       Eq.Refl
	case Zero, Succ(_):    Bool.NoConfusion(h)
	case Succ(_), Zero:    Bool.NoConfusion(h)
	case Succ(a), Succ(b): a.CongrSucc(b, a.EqOfBeq(b, h))
	}
}

theorem (n Nat) BeqOfEq(m Nat, h n == m) Nat.Beq(n, m) == true {
	rewrite h
	exact m.BeqRefl()
}

theorem (n Nat) NeOfBeqFalse(m Nat, h Nat.Beq(n, m) == false) n != m {
	intro e
	rewrite n.BeqOfEq(m, e) at h
	contradiction
}
