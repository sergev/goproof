// Package eq proves facts about equality, beyond the prelude's.
package eq

var (
	[u, v, w Level]
	[A Sort(u)]
	[B Sort(v)]
	[a, b, c A]
)

// Substitution: a property of a holds of b.
theorem Subst[p func(x A) Prop](h a == b, ha p(a)) p(b) {
	exact switch h {
	case Refl: ha
	}
}

// Functions that are equal agree on every argument.
theorem CongrFun[f, g func(x A) B](h f == g, x A) f(x) == g(x) {
	rewrite h
}

// Equal functions applied to equal arguments.
theorem Congr[f, g func(x A) B](hf f == g, h a == b) f(a) == g(b) {
	rewrite hf, h
}

theorem CongrArg2[C Sort(w), a1, a2 A, b1, b2 B](f func(x A, y B) C, ha a1 == a2, hb b1 == b2) f(a1, b1) == f(a2, b2) {
	rewrite ha, hb
}

// Inequality is symmetric.
theorem NeSymm(h a != b) b != a {
	intro e
	exact h(e.Symm())
}

theorem NeOfNe[f func(x A) B](h f(a) != f(b)) a != b {
	intro e
	exact h(CongrArg(f, e))
}

var [X, Y, Z Sort(u)]

// Transport along an equation of types, in both directions.
func (h Eq[Sort(u), X](Y)) Mp(x X) Y { Cast(h, x) }

func (h Eq[Sort(u), X](Y)) Mpr(y Y) X { Cast(h.Symm(), y) }

// Casts compute on reflexivity, and compose.
theorem CastRefl(x X) Cast(Eq.Refl, x) == x { rfl }

theorem CastCast(h1 X == Y, h2 Y == Z, x X) Cast(h2, Cast(h1, x)) == Cast(h1.Trans(h2), x) {
	exact switch h2 {
	case Refl: Eq.Refl
	}
}

theorem MpMpr(h X == Y, y Y) h.Mp(h.Mpr(y)) == y {
	exact switch h {
	case Refl: Eq.Refl
	}
}

// Heterogeneous equality.
theorem (h a == b) ToHEq() HEq[A, a](A, b) {
	exact switch h {
	case Refl: HEq.Refl
	}
}

var [y X]

theorem (h HEq[A, a](X, y)) Symm() HEq[X, y](A, a) {
	exact switch h {
	case Refl: HEq.Refl
	}
}

var [C Sort(u), z C]

theorem (h1 HEq[A, a](X, y)) Trans(h2 HEq[X, y](C, z)) HEq[A, a](C, z) {
	exact switch h2 {
	case Refl: h1
	}
}

theorem CastHEq(h X == Y, x X) HEq[Y, Cast(h, x)](X, x) {
	exact switch h {
	case Refl: HEq.Refl
	}
}

