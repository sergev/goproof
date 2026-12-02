// Package fin defines the natural numbers below a bound, and proves facts
// about them.
package fin

var [n Nat]

// A natural number below n.
type Fin struct {
	Val  Nat
	IsLt Val < n
}

// Numerals: k is k % (n + 1) in Fin[n + 1].
instance FinOfNat OfNat[Fin[n+1]] {ofNat: func(k Nat) { Fin.Mk[n: n+1](k%(n+1), k.ModLt(n+1, proof { omega })) }}

// The largest value, n.
func Last(m Nat) Fin[m+1] { Fin.Mk[n: m+1](m, proof { omega }) }

// i + 1, in a bound one larger.
func (i Fin[n]) Succ() Fin[n+1] { Fin.Mk[n: n+1](i.Val+1, proof { var h i.Val < n = i.IsLt; omega }) }

// i, in a bound one larger.
func (i Fin[n]) CastSucc() Fin[n+1] { Fin.Mk[n: n+1](i.Val, proof { var h i.Val < n = i.IsLt; omega }) }

// Values are equal when their numbers are.
theorem (i Fin[n]) Ext(j Fin[n], h i.Val == j.Val) i == j {
	cases i {
	case Mk(a, ha):
		cases j {
		case Mk(b, hb):
			var e a == b = h
			subst e
			rfl
		}
	}
}

theorem (i Fin[n]) ExtIff(j Fin[n]) i == j <-> i.Val == j.Val {
	constructor
	intro h; rewrite h
	intro h; exact i.Ext(j, h)
}

@simp
theorem ValMk(k Nat, h k < n) Fin.Mk[n: n](k, h).Val == k { rfl }

@simp
theorem (i Fin[n]) ValSucc() i.Succ().Val == i.Val + 1 { rfl }

@simp
theorem (i Fin[n]) ValCastSucc() i.CastSucc().Val == i.Val { rfl }

@simp
theorem ValLast(m Nat) Last(m).Val == m { rfl }

theorem (i Fin[n]) ValLt() i.Val < n { exact i.IsLt }

theorem (i Fin[n+1]) LeLast() i.Val <= Last(n).Val {
	show i.Val <= n
	var h i.Val < n + 1 = i.IsLt
	omega
}

// Fin[0] is empty.
theorem (i Fin[0]) Elim0() False {
	var h i.Val < 0 = i.IsLt
	omega
}

// Decidable equality, by the numbers.
func DecEqFin(i, j Fin[n]) Decidable[i == j] { DecOfIff[d: NatDecEq[i.Val, j.Val]](i.ExtIff(j)) }

instance FinDecidableEq DecidableEq[Fin[n]] {decEq: DecEqFin}
