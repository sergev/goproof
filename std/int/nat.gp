// Package int proves the laws of a commutative ring for Int.
package int

// Facts about Nat that std/nat proves too, until imports (M9).

theorem (n Nat) zeroAdd() 0 + n == n {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		show Nat.Succ(0 + k) == Nat.Succ(k)
		rewrite ih
	}
}

theorem (n Nat) succAdd(m Nat) n + 1 + m == n + m + 1 {
	induction m {
	case Zero: rfl
	case Succ(k, ih):
		show n + 1 + k + 1 == n + k + 1 + 1
		rewrite ih
	}
}

theorem (n Nat) addComm(m Nat) n + m == m + n {
	induction m {
	case Zero:
		show n == 0 + n
		rewrite n.zeroAdd()
	case Succ(k, ih):
		show n + k + 1 == k + 1 + n
		rewrite k.succAdd(n), ih
	}
}

theorem (n Nat) addAssoc(m, k Nat) n + m + k == n + (m+k) {
	induction k {
	case Zero: rfl
	case Succ(j, ih):
		show n + m + j + 1 == n + (m+j) + 1
		rewrite ih
	}
}

theorem (n Nat) addRightComm(m, k Nat) n + m + k == n + k + m {
	rewrite n.addAssoc(m, k), m.addComm(k), <-n.addAssoc(k, m)
}

theorem (n Nat) addLeftComm(m, k Nat) n + (m+k) == m + (n+k) {
	rewrite <-n.addAssoc(m, k), n.addComm(m), m.addAssoc(n, k)
}

// (a + b) + (c + d) == (a + c) + (b + d).
theorem (a Nat) addAddAdd(b, c, d Nat) a + b + (c+d) == a + c + (b+d) {
	rewrite a.addAssoc(b, c+d), b.addLeftComm(c, d), <-a.addAssoc(c, b+d)
}

theorem (n Nat) zeroMul() 0 * n == 0 {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		show 0*k + 0 == 0
		rewrite ih
	}
}

theorem (n Nat) succMul(m Nat) (n + 1)*m == n*m + m {
	induction m {
	case Zero: rfl
	case Succ(k, ih):
		show (n+1)*k + (n+1) == n*k + n + (k+1)
		rewrite ih
		show n*k + k + n + 1 == n*k + n + k + 1
		rewrite (n * k).addRightComm(k, n)
	}
}

theorem (n Nat) mulComm(m Nat) n * m == m * n {
	induction m {
	case Zero:
		show 0 == 0 * n
		rewrite n.zeroMul()
	case Succ(k, ih):
		show n*k + n == (k+1)*n
		rewrite k.succMul(n), ih
	}
}

theorem (n Nat) leftDistrib(m, k Nat) n*(m+k) == n*m + n*k {
	induction k {
	case Zero: rfl
	case Succ(j, ih):
		show n*(m+j) + n == n*m + (n*j+n)
		rewrite ih, (n * m).addAssoc(n*j, n)
	}
}

theorem (n Nat) rightDistrib(m, k Nat) (n + m)*k == n*k + m*k {
	rewrite (n + m).mulComm(k), k.leftDistrib(n, m), k.mulComm(n), k.mulComm(m)
}

theorem (n Nat) mulAssoc(m, k Nat) n * m * k == n * (m*k) {
	induction k {
	case Zero: rfl
	case Succ(j, ih):
		show n*m*j + n*m == n*(m*j+m)
		rewrite ih, n.leftDistrib(m*j, m)
	}
}

theorem (n Nat) zeroSub() 0 - n == 0 {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		show Nat.Pred(0 - k) == 0
		rewrite ih
	}
}

theorem (n Nat) succSubSucc(m Nat) (n + 1) - (m+1) == n - m {
	induction m {
	case Zero: rfl
	case Succ(k, ih):
		show Nat.Pred((n + 1) - (k + 1)) == Nat.Pred(n-k)
		rewrite ih
	}
}

theorem (n Nat) addSubAdd(m, k Nat) (n + k) - (m+k) == n - m {
	induction k {
	case Zero: rfl
	case Succ(j, ih):
		show (n + j + 1) - (m+j+1) == n - m
		rewrite (n + j).succSubSucc(m + j), ih
	}
}
