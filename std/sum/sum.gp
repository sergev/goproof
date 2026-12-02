// Package sum defines the disjoint union of two types, and proves facts
// about it.
package sum

var (
	[u, v, w Level]
	[A Type(u)]
	[B Type(v)]
	[C Type(w)]
)

// A value of A or of B, tagged with its side.
type Sum inductive {
	Inl(a A)
	Inr(b B)
}

// Case analysis: f on the left, g on the right.
func (s Sum[A, B]) Elim(f func(a A) C, g func(b B) C) C {
	switch s {
	case Inl(a): f(a)
	case Inr(b): g(b)
	}
}

// The other side.
func (s Sum[A, B]) Swap() Sum[B, A] {
	switch s {
	case Inl(a): Inr(a)
	case Inr(b): Inl(b)
	}
}

// Whether the value is on the left.
func (s Sum[A, B]) IsLeft() Bool {
	switch s {
	case Inl(_): true
	case Inr(_): false
	}
}

// f on the left, g on the right, keeping the side.
func (s Sum[A, B]) Map[D Type(u), E Type(v)](f func(a A) D, g func(b B) E) Sum[D, E] {
	switch s {
	case Inl(a): Inl(f(a))
	case Inr(b): Inr(g(b))
	}
}

// Constructors.
theorem InlInj[a1, a2 A](h Sum.Inl[B: B](a1) == Sum.Inl(a2)) a1 == a2 {
	injection h as e
	exact e
}

theorem InrInj[b1, b2 B](h Sum.Inr[A: A](b1) == Sum.Inr(b2)) b1 == b2 {
	injection h as e
	exact e
}

@simp
theorem InlIff(a1, a2 A) Sum.Inl[B: B](a1) == Sum.Inl(a2) <-> a1 == a2 {
	constructor
	intro h; exact InlInj(h)
	intro h; rewrite h
}

@simp
theorem InrIff(b1, b2 B) Sum.Inr[A: A](b1) == Sum.Inr(b2) <-> b1 == b2 {
	constructor
	intro h; exact InrInj(h)
	intro h; rewrite h
}

@simp
theorem InlNeInr(a A, b B) Sum.Inl(a) != Sum.Inr(b) {
	intro h
	injection h
}

@simp
theorem InrNeInl(a A, b B) Sum.Inr(b) != Sum.Inl(a) {
	intro h
	injection h
}

// Decidable equality, when both sides have it.
func DecEqSum[dA DecidableEq[A], dB DecidableEq[B]](s, t Sum[A, B]) Decidable[s == t] {
	switch s, t {
	case Inl(a1), Inl(a2): DecOfIff[d: DecidableEq.decEq(a1, a2)](InlIff(a1, a2))
	case Inl(a), Inr(b):   Decidable.IsFalse(InlNeInr(a, b))
	case Inr(b), Inl(a):   Decidable.IsFalse(InrNeInl(a, b))
	case Inr(b1), Inr(b2): DecOfIff[d: DecidableEq.decEq(b1, b2)](InrIff(b1, b2))
	}
}

instance SumDecidableEq[dA DecidableEq[A], dB DecidableEq[B]] DecidableEq[Sum[A, B]] {decEq: DecEqSum}

// Elim.
@simp
theorem ElimInl(a A, f func(a A) C, g func(b B) C) Sum.Inl(a).Elim(f, g) == f(a) { rfl }

@simp
theorem ElimInr(b B, f func(a A) C, g func(b B) C) Sum.Inr(b).Elim(f, g) == g(b) { rfl }

theorem (s Sum[A, B]) ElimSelf() s.Elim(Sum.Inl, Sum.Inr) == s {
	cases s {
	case Inl(a): rfl
	case Inr(b): rfl
	}
}

// Swap.
@simp
theorem SwapInl(a A) Sum.Inl[B: B](a).Swap() == Sum.Inr(a) { rfl }

@simp
theorem SwapInr(b B) Sum.Inr[A: A](b).Swap() == Sum.Inl(b) { rfl }

@simp
theorem (s Sum[A, B]) SwapSwap() s.Swap().Swap() == s {
	cases s {
	case Inl(a): rfl
	case Inr(b): rfl
	}
}

theorem (s Sum[A, B]) IsLeftSwap() s.Swap().IsLeft() == not(s.IsLeft()) {
	cases s {
	case Inl(a): rfl
	case Inr(b): rfl
	}
}

// Every value is on one side.
theorem (s Sum[A, B]) Cases() (exists(a A) s == Sum.Inl(a)) || (exists(b B) s == Sum.Inr(b)) {
	cases s {
	case Inl(a): left; exact Exists.Intro(a, Eq.Refl)
	case Inr(b): right; exact Exists.Intro(b, Eq.Refl)
	}
}
