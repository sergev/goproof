// Package set defines sets as predicates, and proves their laws. Set
// equality needs extensionality, so it uses the axioms of std/logic.
package set

import "std/logic"

var (
	[u Level]
	[A Type(u)]
)

// A set of A: a predicate. Set-builder notation is a literal of a
// function: Set[Nat]{func(n Nat) { n > 2 }}.
type Set struct {
	Pred func(a A) Prop
}

// Membership.
func (s Set[A]) Has(x A) Prop { s.Pred(x) }

// The empty set and the set of all values.
func Empty() Set[A] { Set[A]{func(x A) { False }} }

func Univ() Set[A] { Set[A]{func(x A) { True }} }

// Operations.
func (s Set[A]) Union(t Set[A]) Set[A] { Set[A]{func(x A) { s.Has(x) || t.Has(x) }} }

func (s Set[A]) Inter(t Set[A]) Set[A] { Set[A]{func(x A) { s.Has(x) && t.Has(x) }} }

func (s Set[A]) Diff(t Set[A]) Set[A] { Set[A]{func(x A) { s.Has(x) && !t.Has(x) }} }

func (s Set[A]) Compl() Set[A] { Set[A]{func(x A) { !s.Has(x) }} }

func (s Set[A]) Subset(t Set[A]) Prop { forall(x A) s.Has(x) -> t.Has(x) }

// Membership in each, for simp.
@simp
theorem HasEmpty(x A) !Empty[A: A]().Has(x) {
	intro h
	exact h
}

@simp
theorem HasUniv(x A) Univ[A: A]().Has(x) { exact True.Intro }

// Not @simp: simp would match Set{p} against every set, by eta.
theorem HasMk(p func(a A) Prop, x A) Set[A]{p}.Has(x) <-> p(x) { exact IffRefl(_) }

@simp
theorem (s Set[A]) HasUnion(t Set[A], x A) s.Union(t).Has(x) <-> s.Has(x) || t.Has(x) { exact IffRefl(_) }

@simp
theorem (s Set[A]) HasInter(t Set[A], x A) s.Inter(t).Has(x) <-> s.Has(x) && t.Has(x) { exact IffRefl(_) }

@simp
theorem (s Set[A]) HasDiff(t Set[A], x A) s.Diff(t).Has(x) <-> s.Has(x) && !t.Has(x) { exact IffRefl(_) }

@simp
theorem (s Set[A]) HasCompl(x A) s.Compl().Has(x) <-> !s.Has(x) { exact IffRefl(_) }

// Sets with the same elements are equal.
theorem (s Set[A]) Ext(t Set[A], h forall(x A) s.Has(x) <-> t.Has(x)) s == t {
	cases s {
	case Mk(p):
		cases t {
		case Mk(q):
			var e p == q = logic.Funext(func(x A) { logic.Propext(h(x)) })
			rewrite e
		}
	}
}

theorem (s Set[A]) ExtIff(t Set[A]) s == t <-> forall(x A) s.Has(x) <-> t.Has(x) {
	constructor
	intro h, x; rewrite h
	intro h; exact s.Ext(t, h)
}

// Subsets.
theorem (s Set[A]) SubsetRefl() s.Subset(s) {
	intro x, h
	exact h
}

theorem (s Set[A]) SubsetTrans(t, r Set[A], h1 s.Subset(t), h2 t.Subset(r)) s.Subset(r) {
	intro x, h
	exact h2(x, h1(x, h))
}

theorem (s Set[A]) SubsetAntisymm(t Set[A], h1 s.Subset(t), h2 t.Subset(s)) s == t {
	apply s.Ext(t)
	intro x
	exact Iff.Mk(h1(x), h2(x))
}

theorem (s Set[A]) EmptySubset() Empty[A: A]().Subset(s) {
	intro x, h
	exfalso
	exact h
}

theorem (s Set[A]) SubsetUniv() s.Subset(Univ()) {
	intro x, _
	exact True.Intro
}

theorem (s Set[A]) InterSubsetLeft(t Set[A]) s.Inter(t).Subset(s) {
	intro x, h
	exact h.left
}

theorem (s Set[A]) InterSubsetRight(t Set[A]) s.Inter(t).Subset(t) {
	intro x, h
	exact h.right
}

theorem (s Set[A]) SubsetUnionLeft(t Set[A]) s.Subset(s.Union(t)) {
	intro x, h
	left
	exact h
}

theorem (s Set[A]) SubsetUnionRight(t Set[A]) t.Subset(s.Union(t)) {
	intro x, h
	right
	exact h
}

// Union and intersection are commutative and associative, and distribute
// over each other.
theorem (s Set[A]) UnionComm(t Set[A]) s.Union(t) == t.Union(s) {
	apply s.Union(t).Ext(t.Union(s))
	intro x
	simp
	exact logic.OrComm()
}

theorem (s Set[A]) InterComm(t Set[A]) s.Inter(t) == t.Inter(s) {
	apply s.Inter(t).Ext(t.Inter(s))
	intro x
	simp
	exact logic.AndComm()
}

theorem (s Set[A]) UnionAssoc(t, r Set[A]) s.Union(t).Union(r) == s.Union(t.Union(r)) {
	apply s.Union(t).Union(r).Ext(s.Union(t.Union(r)))
	intro x
	simp
	exact logic.OrAssoc()
}

theorem (s Set[A]) InterAssoc(t, r Set[A]) s.Inter(t).Inter(r) == s.Inter(t.Inter(r)) {
	apply s.Inter(t).Inter(r).Ext(s.Inter(t.Inter(r)))
	intro x
	simp
	exact logic.AndAssoc()
}

theorem (s Set[A]) InterUnionDistrib(t, r Set[A]) s.Inter(t.Union(r)) == s.Inter(t).Union(s.Inter(r)) {
	apply s.Inter(t.Union(r)).Ext(s.Inter(t).Union(s.Inter(r)))
	intro x
	simp
	exact logic.AndOrDistrib()
}

theorem (s Set[A]) UnionInterDistrib(t, r Set[A]) s.Union(t.Inter(r)) == s.Union(t).Inter(s.Union(r)) {
	apply s.Union(t.Inter(r)).Ext(s.Union(t).Inter(s.Union(r)))
	intro x
	simp
	exact logic.OrAndDistrib()
}

// De Morgan's law for the union; the one for the intersection needs
// excluded middle (std/classical).
theorem (s Set[A]) ComplUnion(t Set[A]) s.Union(t).Compl() == s.Compl().Inter(t.Compl()) {
	apply s.Union(t).Compl().Ext(s.Compl().Inter(t.Compl()))
	intro x
	simp
	exact logic.NotOr()
}

theorem (s Set[A]) ComplInterSuperset(t Set[A]) s.Compl().Union(t.Compl()).Subset(s.Inter(t).Compl()) {
	intro x, h, {hs, ht}
	cases h {
	case Inl(n): exact n(hs)
	case Inr(n): exact n(ht)
	}
}

@simp
theorem (s Set[A]) UnionEmpty() s.Union(Empty()) == s {
	apply s.Union(Empty()).Ext(s)
	intro x
	simp
}

@simp
theorem (s Set[A]) InterUniv() s.Inter(Univ()) == s {
	apply s.Inter(Univ()).Ext(s)
	intro x
	simp
}

@simp
theorem (s Set[A]) UnionSelf() s.Union(s) == s {
	apply s.Union(s).Ext(s)
	intro x
	constructor
	intro h
	cases h {
	case Inl(a): exact a
	case Inr(a): exact a
	}
	intro h; left; exact h
}

@simp
theorem (s Set[A]) InterSelf() s.Inter(s) == s {
	apply s.Inter(s).Ext(s)
	intro x
	constructor
	intro h; exact h.left
	intro h; exact And.Mk(h, h)
}
