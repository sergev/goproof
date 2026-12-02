package prelude

// Division and remainder: n == d * (n / d) + n % d, and n % d < d for
// d > 0. Nat.DivAux and Nat.ModAux subtract d while it fits, with n + 1
// steps of fuel (§5.7).

theorem (b Bool) EqFalseOfNe(h !(b == true)) b == false {
	cases b {
	case false: rfl
	case true:  exact False.Rec[motive: func(_ False) { Bool.true == false }](h(Eq.Refl))
	}
}

// m < n: n <= m is false.
theorem (m Nat) BleFalse(n Nat, h m < n) Nat.Ble(n, m) == false {
	exact Nat.Ble(n, m).EqFalseOfNe(func(hle n <= m) { m.LtIrrefl(m.LtOfLtOfLe(n, m, h, hle)) })
}

// One step of the fuel.
theorem (k Nat) DivAuxSucc(m, n Nat, h1 1 <= n, h2 n <= m) Nat.DivAux(k+1, m, n) == Nat.DivAux(k, m-n, n) + 1 {
	show Bool.Rec[motive: func(_ Bool) { Nat }](0, Bool.Rec[motive: func(_ Bool) { Nat }](0, Nat.DivAux(k, m-n, n)+1, Nat.Ble(n, m)), Nat.Ble(1, n)) == Nat.DivAux(k, m-n, n) + 1
	rewrite h1, h2
}

theorem (k Nat) ModAuxSucc(m, n Nat, h1 1 <= n, h2 n <= m) Nat.ModAux(k+1, m, n) == Nat.ModAux(k, m-n, n) {
	show Bool.Rec[motive: func(_ Bool) { Nat }](m, Bool.Rec[motive: func(_ Bool) { Nat }](m, Nat.ModAux(k, m-n, n), Nat.Ble(n, m)), Nat.Ble(1, n)) == Nat.ModAux(k, m-n, n)
	rewrite h1, h2
}

theorem (k Nat) DivAuxLt(m, n Nat, h m < n) Nat.DivAux(k+1, m, n) == 0 {
	show Bool.Rec[motive: func(_ Bool) { Nat }](0, Bool.Rec[motive: func(_ Bool) { Nat }](0, Nat.DivAux(k, m-n, n)+1, Nat.Ble(n, m)), Nat.Ble(1, n)) == 0
	rewrite m.BleFalse(n, h)
	cases Nat.Ble(1, n)
	all { rfl }
}

theorem (k Nat) ModAuxLt(m, n Nat, h m < n) Nat.ModAux(k+1, m, n) == m {
	show Bool.Rec[motive: func(_ Bool) { Nat }](m, Bool.Rec[motive: func(_ Bool) { Nat }](m, Nat.ModAux(k, m-n, n), Nat.Ble(n, m)), Nat.Ble(1, n)) == m
	rewrite m.BleFalse(n, h)
	cases Nat.Ble(1, n)
	all { rfl }
}

// m - n < m, for 0 < n <= m.
theorem (m Nat) SubLt(n Nat, h1 1 <= n, h2 n <= m) m - n < m {
	calc {
		m - n + 1 <= m - n + n : (m - n).AddLeAddLeft(1, n, h1)
		_ == m                 : m.SubAddCancel(n, h2)
	}
}

theorem (f Nat) DivModAux(m, n Nat, h m < f) n*Nat.DivAux(f, m, n) + Nat.ModAux(f, m, n) == m {
	induction f generalizing m {
	case Zero: contradiction
	case Succ(k, ih):
		cases n {
		case Zero: exact m.ZeroAdd()
		case Succ(j):
			cases m.LtOrGe(j + 1) {
			case Inl(hlt):
				rewrite k.DivAuxLt(m, j+1, hlt), k.ModAuxLt(m, j+1, hlt)
				exact m.ZeroAdd()
			case Inr(hge):
				rewrite k.DivAuxSucc(m, j+1, Nat.ZeroLe(j), hge), k.ModAuxSucc(m, j+1, Nat.ZeroLe(j), hge)
				rewrite (j + 1).MulSucc(Nat.DivAux(k, m-(j+1), j+1))
				rewrite ((j + 1) * Nat.DivAux(k, m-(j+1), j+1)).AddRightComm(j+1, Nat.ModAux(k, m-(j+1), j+1))
				rewrite ih(m-(j+1), (m - (j + 1)).LtOfLtOfLe(m, k, m.SubLt(j+1, Nat.ZeroLe(j), hge), m.LeOfSuccLeSucc(k, h)))
				exact m.SubAddCancel(j+1, hge)
			}
		}
	}
}

theorem (n Nat) DivAddMod(d Nat) d*(n/d) + n%d == n { exact (n + 1).DivModAux(n, d, (n + 1).LeRefl()) }

theorem (f Nat) ModAuxBound(m, n Nat, hn 0 < n, h m < f) Nat.ModAux(f, m, n) < n {
	induction f generalizing m {
	case Zero: contradiction
	case Succ(k, ih):
		cases m.LtOrGe(n) {
		case Inl(hlt):
			rewrite k.ModAuxLt(m, n, hlt)
			exact hlt
		case Inr(hge):
			rewrite k.ModAuxSucc(m, n, hn, hge)
			exact ih(m-n, (m - n).LtOfLtOfLe(m, k, m.SubLt(n, hn, hge), m.LeOfSuccLeSucc(k, h)))
		}
	}
}

theorem (n Nat) ModLt(d Nat, h 0 < d) n % d < d { exact (n + 1).ModAuxBound(n, d, h, (n + 1).LeRefl()) }
