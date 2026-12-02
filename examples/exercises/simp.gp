package exercises

import (
	"std/bool"
	"std/fin"
	"std/nat"
	"std/option"
	"std/order"
	"std/prod"
	"std/set"
	"std/strings"
	"std/sum"
)

// simp closes routine goals of each package with its @simp lemmas alone.
theorem SimpOption(o option.Option[Nat], f func(n Nat) Nat) o.Map(func(n Nat) { n }).Map(f) == o.Map(f) { simp }

theorem SimpGetD() option.Option.Some(3).Map(func(n Nat) { n + 1 }).GetD(0) == 4 { simp }

theorem SimpSum(s sum.Sum[Nat, Bool]) s.Swap().Swap() == s { simp }

theorem SimpFin(i fin.Fin[3]) i.Succ().CastSucc().Val == i.Val + 1 { simp }

theorem SimpBool(x, y Bool) not(and(x, true)) == or(not(x), false) { simp }

theorem SimpDecide(x Bool) and(x, not(x)) == false && decide(x == true) == x { simp }

theorem SimpProd(p Prod[Nat, Bool]) p.Swap().Swap().fst == p.fst { simp }

theorem SimpString(s String) s.Append("").Length() == s.Length() { simp }

theorem SimpOrder(a Int) order.Max(a, a) == order.Min(a, a) { simp }

theorem SimpPow(a, n Nat) a^0 * 1^n == 1 { simp }

theorem SimpList(xs, ys List[Nat]) xs.Append(ys).Reverse().Length() == ys.Length() + xs.Length() { simp }

theorem SimpMap(xs List[Nat]) xs.Reverse().Map(func(n Nat) { n }).Reverse() == xs { simp }

theorem SimpSet(s set.Set[Nat]) s.Union(set.Empty()).Inter(set.Univ()) == s { simp }

theorem SimpBoolUsed(x Bool) or(x, x) == x { exact x.OrSelf() }

theorem SimpStringUsed(s String) s.Append("") == s { exact s.AppendEmpty() }

theorem SimpProdUsed(a, b Nat) Prod.Mk(a, b).Swap() == Prod.Mk(b, a) { exact prod.SwapMk(a, b) }

theorem SimpNatUsed(a Nat) a^1 == a { exact a.PowOne() }

theorem SimpOrderUsed(a, b Nat) order.Min(a, b) <= a { exact order.MinLeLeft(a, b) }
