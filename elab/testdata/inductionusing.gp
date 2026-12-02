package p

// induction x using r (§7.5).

// Strong induction on Nat, as an eliminator.
theorem StrongRec[motive func(n Nat) Prop](step forall(n Nat) (forall(m Nat) m < n -> motive(m)) -> motive(n), n Nat) motive(n) {
	exact WellFounded.Fix[C: motive](NatLtWf(), step, n)
}

theorem Pos(n Nat) n == 0 || n >= 1 {
	induction n using StrongRec {
	case step(n, ih): omega
	}
}

// Without a case block, the goals stay, named after the parameters.
theorem PosDefault(n Nat) n == 0 || n >= 1 {
	induction n using StrongRec
	omega
}

func half(n Nat) Nat {
	switch n {
	case Zero:          0
	case Succ(Zero):    0
	case Succ(Succ(k)): half(k) + 1
	}
}

// The induction hypothesis at a smaller value than the predecessor.
theorem HalfLe(n Nat) half(n) <= n {
	induction n using StrongRec {
	case step(n, ih):
		cases n {
		case Zero: rfl
		case Succ(k):
			cases k {
			case Zero: rfl
			case Succ(j):
				unfold half
				specialize ih(j, proof { omega })
				omega
			}
		}
	}
}

// An eliminator with two cases, and generalizing.
theorem TwoStep[motive func(n Nat) Prop](zero motive(0), one motive(1), step forall(k Nat) motive(k) -> motive(k+2), n Nat) motive(n) {
	induction n using StrongRec {
	case step(n, ih):
		cases n {
		case Zero: exact zero
		case Succ(k):
			cases k {
			case Zero:    exact one
			case Succ(j): exact step(j, ih(j, proof { omega }))
			}
		}
	}
}

theorem Even(n, m Nat, h m == n % 2) m < 2 {
	induction n using TwoStep generalizing m {
	case zero:       omega
	case one:        omega
	case step(k, _): omega
	}
}
