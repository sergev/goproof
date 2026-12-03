// Package prelude declares the names that every package sees (spec
// §6.13). The kernel declares Nat, Bool, and the operations on Nat; they
// are in scope here.
package prelude

// The true proposition.
type True inductive Prop {
	Intro
}

// The false proposition: it has no proof.
type False inductive Prop {
}

// Equality, written a == b. The left side is a parameter, so Refl has no
// fields.
type Eq[u Level, A Sort(u), a A] inductive(b A) Prop {
	Refl : Eq[A, a](a)
}

// Heterogeneous equality: a and b may have different types. NoConfusion
// uses it for fields whose types depend on earlier fields.
type HEq[u Level, A Sort(u), a A] inductive(B Sort(u), b B) Prop {
	Refl : HEq[A, a](A, a)
}

// Negation, written !a.
func Not(a Prop) Prop { a -> False }

// Conjunction, written a && b.
type And[a, b Prop] struct Prop {
	left  a
	right b
}

// Disjunction, written a || b.
type Or[a, b Prop] inductive Prop {
	Inl(h a)
	Inr(h b)
}

// Equivalence, written a <-> b.
type Iff[a, b Prop] struct Prop {
	mp  a -> b
	mpr b -> a
}

// The existential quantifier, written exists(x A) p(x).
type Exists[u Level, A Sort(u), p func(A) Prop] inductive Prop {
	Intro(w A, h p(w))
}

// A type with an element.
type Nonempty[u Level, A Sort(u)] inductive Prop {
	Intro(x A)
}

// A proposition decided: a class, resolved for the conditions of if
// (spec §5.11).
@class
type Decidable[p Prop] inductive {
	IsFalse(h Not(p))
	IsTrue(h p)
}

// The axiom behind sorry (spec §8.7).
axiom SorryAx[u Level, A Sort(u)]() A

var (
	[u, v Level]
	[A Sort(u)]
	[B Sort(v)]
	[a, b, c A]
)

// Equality is symmetric.
theorem (h Eq[A, a](b)) Symm() b == a {
	exact switch h {
	case Refl: Eq.Refl
	}
}

// Equality is transitive.
theorem (h1 Eq[A, a](b)) Trans(h2 b == c) a == c {
	exact switch h2 {
	case Refl: h1
	}
}

// Inequality is symmetric.
theorem NeSymm(h a != b) b != a {
	exact func(e b == a) { h(e.Symm()) }
}

// Functions respect equality.
theorem CongrArg(f func(x A) B, h a == b) f(a) == f(b) {
	exact switch h {
	case Refl: Eq.Refl
	}
}

// Cast along an equation of types.
func Cast[w Level, X, Y Sort(w)](h X == Y, x X) Y {
	Eq.Rec[motive: func(T Sort(w), _ X == T) { T }](x, h)
}

theorem HEqCast[w Level, X, Y Sort(w), x X, y Y](h HEq[X, x](Y, y)) forall(e X == Y) Cast(e, x) == y {
	exact switch h {
	case Refl: func(e X == X) { Eq.Refl }
	}
}

// Heterogeneous equality at one type is equality: switch uses it once the
// types agree.
theorem (h HEq[A, a](A, b)) ToEq() a == b { exact HEqCast(h)(Eq.Refl) }
