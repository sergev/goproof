package exercises

import (
	"std/classical"
	"std/logic"
	"std/set"
)

// The distributive laws, from membership: simp reduces each side to
// propositions, and std/logic distributes them.
theorem InterUnion(s, t, r set.Set[Nat]) s.Inter(t.Union(r)) == s.Inter(t).Union(s.Inter(r)) {
	apply s.Inter(t.Union(r)).Ext(s.Inter(t).Union(s.Inter(r)))
	intro x
	simp
	exact logic.AndOrDistrib()
}

theorem UnionInter(s, t, r set.Set[Nat]) s.Union(t.Inter(r)) == s.Union(t).Inter(s.Union(r)) {
	apply s.Union(t.Inter(r)).Ext(s.Union(t).Inter(s.Union(r)))
	intro x
	simp
	exact logic.OrAndDistrib()
}

// De Morgan's laws. The one for the intersection needs excluded middle.
theorem ComplUnion(s, t set.Set[Nat]) s.Union(t).Compl() == s.Compl().Inter(t.Compl()) {
	apply s.Union(t).Compl().Ext(s.Compl().Inter(t.Compl()))
	intro x
	simp
	exact logic.NotOr()
}

theorem ComplInter(s, t set.Set[Nat]) s.Inter(t).Compl() == s.Compl().Union(t.Compl()) {
	apply s.Inter(t).Compl().Ext(s.Compl().Union(t.Compl()))
	intro x
	simp
	constructor
	intro h
	cases classical.Em(s.Has(x)) {
	case Inl(hs): right; intro ht; exact h(And.Mk(hs, ht))
	case Inr(ns): left; exact ns
	}
	intro h, {hs, ht}
	cases h {
	case Inl(ns): exact ns(hs)
	case Inr(nt): exact nt(ht)
	}
}

// Set-builder notation: the even and the odd numbers are disjoint.
func evens() set.Set[Nat] { set.Set[Nat]{func(n Nat) { n % 2 == 0 }} }

func odds() set.Set[Nat] { set.Set[Nat]{func(n Nat) { n % 2 == 1 }} }

theorem EvensOdds() evens().Inter(odds()) == set.Empty() {
	apply evens().Inter(odds()).Ext(set.Empty())
	intro x
	simp evens, odds, set.HasMk
	constructor
	intro {h1, h2}; omega
	intro h; exfalso; exact h
}

theorem FourEven() evens().Has(4) { exact Eq.Refl }
