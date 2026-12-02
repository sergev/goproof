package prelude

// Multiplication (§5.7) recurses on its second argument.
@simp
theorem (n Nat) MulZero() n * 0 == 0 { rfl }

theorem (n Nat) MulSucc(m Nat) n*Nat.Succ(m) == n*m + n { rfl }

@simp
theorem (n Nat) ZeroMul() 0 * n == 0 {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		show 0*k + 0 == 0
		rewrite ih
	}
}

theorem (n Nat) SuccMul(m Nat) Nat.Succ(n)*m == n*m + m {
	induction m {
	case Zero: rfl
	case Succ(k, ih):
		show Nat.Succ(n)*k + Nat.Succ(n) == n*k + n + Nat.Succ(k)
		rewrite ih
		show Nat.Succ(n*k + k + n) == Nat.Succ(n*k+n+k)
		rewrite (n * k).AddRightComm(k, n)
	}
}

@simp
theorem (n Nat) MulOne() n * 1 == n {
	show 0 + n == n
	rewrite n.ZeroAdd()
}

@simp
theorem (n Nat) OneMul() 1 * n == n {
	rewrite Nat.SuccMul, Nat.ZeroMul, Nat.ZeroAdd
}

theorem (n Nat) MulComm(m Nat) n * m == m * n {
	induction m {
	case Zero:
		show 0 == 0 * n
		rewrite n.ZeroMul()
	case Succ(k, ih):
		show n*k + n == Nat.Succ(k)*n
		rewrite k.SuccMul(n), ih
	}
}

theorem (n Nat) LeftDistrib(m, k Nat) n*(m+k) == n*m + n*k {
	induction k {
	case Zero: rfl
	case Succ(j, ih):
		show n*(m+j) + n == n*m + (n*j+n)
		rewrite ih, (n * m).AddAssoc(n*j, n)
	}
}

theorem (n Nat) RightDistrib(m, k Nat) (n + m)*k == n*k + m*k {
	rewrite (n + m).MulComm(k), k.LeftDistrib(n, m), k.MulComm(n), k.MulComm(m)
}

theorem (n Nat) MulAssoc(m, k Nat) n * m * k == n * (m*k) {
	induction k {
	case Zero: rfl
	case Succ(j, ih):
		show n*m*j + n*m == n*(m*j+m)
		rewrite ih, n.LeftDistrib(m*j, m)
	}
}

theorem (n Nat) MulLeftComm(m, k Nat) n * (m*k) == m * (n*k) {
	rewrite <-n.MulAssoc(m, k), n.MulComm(m), m.MulAssoc(n, k)
}

theorem (n Nat) MulEqZero(m Nat, h n * m == 0) n == 0 || m == 0 {
	cases m {
	case Zero: right; rfl
	case Succ(k):
		cases n {
		case Zero: left; rfl
		case Succ(j):
			contradiction
		}
	}
}
