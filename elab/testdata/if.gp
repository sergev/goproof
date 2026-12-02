package p

// if through Ite and Dite, with Decidable instances (§5.11, §8.5).

func max(m, n Nat) Nat {
	if m <= n { n } else { m }
}

func sign(a Int) Int {
	if a < 0 { -1 } else if a == 0 { 0 } else { 1 }
}

func pred(n Nat) Nat {
	if h := n == 0 { 0 } else { n - 1 }
}

func both(a, b Bool) Nat {
	if a && !(b == true) { 1 } else { 0 }
}

func logic(m, n Nat) Nat {
	if (m < n || m == n) <-> True { 1 } else { 0 }
}

#eval max(3, 7)
#eval max(9, 2)
#eval sign(-5)
#eval sign(0)
#eval sign(8)
#eval pred(5)
#eval both(true, false)
#eval both(true, true)
#eval logic(2, 2)
#eval logic(3, 2)
#print max
#print sign
#print pred

// decide (§5.7).
#eval decide(3 < 2)
#eval decide(2 == 2 || False)
#eval decide(Int.OfNat(1) <= Int.NegSucc(0))
#check decide(3 < 2)

// Proofs by cases on the decision.
theorem maxEither(m, n Nat) max(m, n) == m || max(m, n) == n {
	show Ite(m <= n, BoolDec[Nat.Ble(m, n)], n, m) == m || Ite(m <= n, BoolDec[Nat.Ble(m, n)], n, m) == n
	cases BoolDec[Nat.Ble(m, n)] {
	case IsFalse(_): exact Or.Inl(Eq.Refl)
	case IsTrue(_):  exact Or.Inr(Eq.Refl)
	}
}

theorem maxLe(m, n Nat, h m <= n) max(m, n) == n {
	show Ite(m <= n, BoolDec[Nat.Ble(m, n)], n, m) == n
	cases BoolDec[Nat.Ble(m, n)] {
	case IsFalse(nh): exact False.Rec[motive: func(_ False) { m == n }](nh(h))
	case IsTrue(_):   rfl
	}
}
