package examples

import (
	"std/bool"
	"std/fin"
	"std/option"
	"std/prod"
	"std/strings"
	"std/subtype"
	"std/sum"
)

// Options.
func safeDiv(a, b Nat) option.Option[Nat] {
	switch b {
	case Zero:    None
	case Succ(_): Some(a / b)
	}
}

theorem SafeDivZero(a Nat) safeDiv(a, 0) == option.Option.None { rfl }

theorem SafeDivMapGetD(a, b Nat) safeDiv(a, b).Map(func(n Nat) { n + 1 }).GetD(1) == safeDiv(a, b).GetD(0) + 1 {
	exact safeDiv(a, b).GetDMap(func(n Nat) { n + 1 }, 0)
}

theorem OptionMapMap(o option.Option[Nat]) o.Map(func(n Nat) { n + 1 }).Map(func(n Nat) { n * 2 }) == o.Map(func(n Nat) { (n + 1) * 2 }) {
	simp
}

theorem SomeNe() option.Option.Some(1) != option.Option.Some(2) { decide }

// Sums.
theorem SumSwapSwap(s sum.Sum[Nat, Bool]) s.Swap().Swap() == s { simp }

theorem SumElim() sum.Sum.Inl[B: Bool](3).Elim(func(n Nat) { n }, func(b Bool) { 0 }) == 3 { simp }

theorem SumNe() sum.Sum.Inl[B: Bool](3) != sum.Sum.Inr(true) { decide }

// Subtypes: the positive numbers.
type posNat = subtype.Subtype[Nat, func(n Nat) { 0 < n }]

theorem PosNatExt(x, y posNat, h x.Val == y.Val) x == y { exact x.Ext(y, h) }

// Fin: numerals wrap around.
theorem FinWrap() Nat(fin.Fin[3](4).Val) == 1 { rfl }

theorem FinLast() fin.Last(4).Val == 4 { simp }

theorem FinNe() fin.Fin[3](0) != fin.Fin[3](2) { decide }

// Booleans.
theorem BoolDeMorgan(x, y Bool) not(and(x, y)) == or(not(x), not(y)) { exact x.NotAnd(y) }

theorem BoolOrComm(x, y Bool) or(x, y) == or(y, x) { exact x.OrComm(y) }

theorem BoolAndTrue(x, y Bool, h and(x, y) == true) x == true {
	simp at h
	exact h.left
}

theorem DecideLt() decide(2 < 3) == true { simp }

// Pairs.
theorem PairSwap(a Nat, b Bool) Prod.Mk(a, b).Swap().Swap() == Prod.Mk(a, b) { simp }

theorem PairExt(p, q Prod[Nat, Nat], h1 p.fst == q.fst, h2 p.snd == q.snd) p == q { exact p.Ext(q, h1, h2) }

// Strings.
theorem StringLength() "ab".Append("cd").Length() == 4 { simp }

theorem StringAssoc(s, t, r String) s.Append(t).Append(r) == s.Append(t.Append(r)) { exact s.AppendAssoc(t, r) }
