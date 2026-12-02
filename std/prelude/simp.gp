package prelude

// The basic laws of the default simp set (spec §7.8).

var (
	[u Level]
	[A Sort(u)]
	[a, b, c, a2, b2 Prop]
)

// Equivalence is an equivalence relation.
theorem IffRefl(p Prop) p <-> p { exact Iff.Mk(func(x p) { x }, func(x p) { x }) }

theorem (h a <-> b) Symm() b <-> a { exact Iff.Mk(h.mpr, h.mp) }

theorem (h1 a <-> b) Trans(h2 b <-> c) a <-> c {
	exact Iff.Mk(func(x a) { h2.mp(h1.mp(x)) }, func(z c) { h1.mpr(h2.mpr(z)) })
}

// The proofs of simp: equal propositions are equivalent, and the
// connectives respect equivalence.
theorem IffOfEq(h a == b) a <-> b {
	exact Iff.Mk(func(x a) { Cast(h, x) }, func(y b) { Cast(h.Symm(), y) })
}

theorem IffTrueIntro(h a) a <-> True {
	exact Iff.Mk(func(_ a) { True.Intro }, func(_ True) { h })
}

theorem IffFalseIntro(h !a) a <-> False {
	exact Iff.Mk(h, func(f False) { False.Rec[motive: func(_ False) { a }](f) })
}

theorem AndCongr(ha a <-> a2, hb b <-> b2) a && b <-> a2 && b2 {
	exact Iff.Mk(func(h a && b) { And.Mk(ha.mp(h.left), hb.mp(h.right)) }, func(h a2 && b2) { And.Mk(ha.mpr(h.left), hb.mpr(h.right)) })
}

theorem OrCongr(ha a <-> a2, hb b <-> b2) a || b <-> a2 || b2 {
	exact Iff.Mk(
		func(h a || b) { Or.Rec[motive: func(_ a || b) { a2 || b2 }](func(x a) { Or.Inl(ha.mp(x)) }, func(y b) { Or.Inr(hb.mp(y)) }, h) },
		func(h a2 || b2) { Or.Rec[motive: func(_ a2 || b2) { a || b }](func(x a2) { Or.Inl(ha.mpr(x)) }, func(y b2) { Or.Inr(hb.mpr(y)) }, h) },
	)
}

theorem NotCongr(ha a <-> a2) !a <-> !a2 {
	exact Iff.Mk(func(n !a, x a2) { n(ha.mpr(x)) }, func(n !a2, x a) { n(ha.mp(x)) })
}

theorem ImpCongr(ha a <-> a2, hb b <-> b2) (a -> b) <-> (a2 -> b2) {
	exact Iff.Mk(func(f a -> b, x a2) { hb.mp(f(ha.mpr(x))) }, func(f a2 -> b2, x a) { hb.mpr(f(ha.mp(x))) })
}

theorem IffCongr(ha a <-> a2, hb b <-> b2) (a <-> b) <-> (a2 <-> b2) {
	exact Iff.Mk(
		func(h a <-> b) { Iff.Mk(func(x a2) { hb.mp(h.mp(ha.mpr(x))) }, func(y b2) { ha.mp(h.mpr(hb.mpr(y))) }) },
		func(h a2 <-> b2) { Iff.Mk(func(x a) { hb.mpr(h.mp(ha.mp(x))) }, func(y b) { ha.mpr(h.mpr(hb.mp(y))) }) },
	)
}

// The connectives with True and False.
@simp
theorem AndTrue() a && True <-> a {
	exact Iff.Mk(func(h a && True) { h.left }, func(h a) { And.Mk(h, True.Intro) })
}

@simp
theorem TrueAnd() True && a <-> a {
	exact Iff.Mk(func(h True && a) { h.right }, func(h a) { And.Mk(True.Intro, h) })
}

@simp
theorem AndFalse() a && False <-> False {
	exact Iff.Mk(func(h a && False) { h.right }, func(h False) { False.Rec[motive: func(_ False) { a && False }](h) })
}

@simp
theorem FalseAnd() False && a <-> False {
	exact Iff.Mk(func(h False && a) { h.left }, func(h False) { False.Rec[motive: func(_ False) { False && a }](h) })
}

@simp
theorem OrTrue() a || True <-> True {
	exact Iff.Mk(func(_ a || True) { True.Intro }, func(h True) { Or.Inr(h) })
}

@simp
theorem TrueOr() True || a <-> True {
	exact Iff.Mk(func(_ True || a) { True.Intro }, func(h True) { Or.Inl(h) })
}

@simp
theorem OrFalse() a || False <-> a {
	exact Iff.Mk(func(h a || False) { Or.Rec[motive: func(_ a || False) { a }](func(x a) { x }, func(f False) { False.Rec[motive: func(_ False) { a }](f) }, h) }, func(h a) { Or.Inl(h) })
}

@simp
theorem FalseOr() False || a <-> a {
	exact Iff.Mk(func(h False || a) { Or.Rec[motive: func(_ False || a) { a }](func(f False) { False.Rec[motive: func(_ False) { a }](f) }, func(x a) { x }, h) }, func(h a) { Or.Inr(h) })
}

@simp
theorem NotTrue() !True <-> False {
	exact Iff.Mk(func(h !True) { h(True.Intro) }, func(h False) { False.Rec[motive: func(_ False) { !True }](h) })
}

@simp
theorem NotFalseIff() !False <-> True {
	exact Iff.Mk(func(_ !False) { True.Intro }, func(_ True) { func(h False) { h } })
}

@simp
theorem TrueImp() (True -> a) <-> a {
	exact Iff.Mk(func(h True -> a) { h(True.Intro) }, func(h a) { func(_ True) { h } })
}

@simp
theorem FalseImp() (False -> a) <-> True {
	exact Iff.Mk(func(_ False -> a) { True.Intro }, func(_ True) { func(f False) { False.Rec[motive: func(_ False) { a }](f) } })
}

@simp
theorem EqSelf(x A) (x == x) <-> True {
	exact Iff.Mk(func(_ x == x) { True.Intro }, func(_ True) { Eq.Refl })
}

@simp
theorem IffSelf() (a <-> a) <-> True {
	exact Iff.Mk(func(_ a <-> a) { True.Intro }, func(_ True) { Iff.Mk(func(x a) { x }, func(x a) { x }) })
}

@simp
theorem IffTrue() (a <-> True) <-> a {
	exact Iff.Mk(func(h a <-> True) { h.mpr(True.Intro) }, func(x a) { Iff.Mk(func(_ a) { True.Intro }, func(_ True) { x }) })
}

@simp
theorem TrueIff() (True <-> a) <-> a {
	exact Iff.Mk(func(h True <-> a) { h.mp(True.Intro) }, func(x a) { Iff.Mk(func(_ True) { x }, func(_ a) { True.Intro }) })
}

@simp
theorem IffFalse() (a <-> False) <-> !a {
	exact Iff.Mk(func(h a <-> False) { h.mp }, func(n !a) { Iff.Mk(n, func(f False) { False.Rec[motive: func(_ False) { a }](f) }) })
}

@simp
theorem FalseIff() (False <-> a) <-> !a {
	exact Iff.Mk(func(h False <-> a) { h.mpr }, func(n !a) { Iff.Mk(func(f False) { False.Rec[motive: func(_ False) { a }](f) }, n) })
}

// The Boolean functions.
@simp
theorem (x Bool) AndTrue() and(x, true) == x {
	exact switch x {
	case false: Eq.Refl
	case true:  Eq.Refl
	}
}

@simp
theorem (x Bool) TrueAnd() and(true, x) == x { exact Eq.Refl }

@simp
theorem (x Bool) AndFalse() and(x, false) == false {
	exact switch x {
	case false: Eq.Refl
	case true:  Eq.Refl
	}
}

@simp
theorem (x Bool) FalseAnd() and(false, x) == false { exact Eq.Refl }

@simp
theorem (x Bool) OrTrue() or(x, true) == true {
	exact switch x {
	case false: Eq.Refl
	case true:  Eq.Refl
	}
}

@simp
theorem (x Bool) TrueOr() or(true, x) == true { exact Eq.Refl }

@simp
theorem (x Bool) OrFalse() or(x, false) == x {
	exact switch x {
	case false: Eq.Refl
	case true:  Eq.Refl
	}
}

@simp
theorem (x Bool) FalseOr() or(false, x) == x { exact Eq.Refl }

@simp
theorem (x Bool) NotNot() not(not(x)) == x {
	exact switch x {
	case false: Eq.Refl
	case true:  Eq.Refl
	}
}

// Under binders: the congruences of simp, with no axiom (spec §7.8).
theorem ForallCongr[p, q func(x A) Prop](h forall(x A) p(x) <-> q(x)) (forall(x A) p(x)) <-> (forall(x A) q(x)) {
	exact Iff.Mk(func(f forall(x A) p(x), x A) { h(x).mp(f(x)) }, func(f forall(x A) q(x), x A) { h(x).mpr(f(x)) })
}

theorem ExistsCongr[p, q func(x A) Prop](h forall(x A) p(x) <-> q(x)) (exists(x A) p(x)) <-> (exists(x A) q(x)) {
	constructor
	{
		intro {x, hx}
		exact Exists.Intro(x, h(x).mp(hx))
	}
	{
		intro {x, hx}
		exact Exists.Intro(x, h(x).mpr(hx))
	}
}

// ImpCongrCtx is ImpCongr where the consequent is simplified with the
// simplified antecedent as a hypothesis.
theorem ImpCongrCtx(ha a <-> a2, hb a2 -> (b <-> b2)) (a -> b) <-> (a2 -> b2) {
	exact Iff.Mk(func(f a -> b, x a2) { hb(x).mp(f(ha.mpr(x))) }, func(f a2 -> b2, x a) { hb(ha.mp(x)).mpr(f(ha.mp(x))) })
}

// Quantifiers whose body became trivial.
@simp
theorem ExistsFalse() (exists(x A) False) <-> False {
	exact Iff.Mk(
		func(h exists(x A) False) {
			switch h {
			case Intro(_, f): f
			}
		},
		func(f False) { False.Rec[motive: func(_ False) { exists(x A) False }](f) },
	)
}

@simp
theorem ForallTrue() (forall(x A) True) <-> True {
	exact Iff.Mk(func(_ forall(x A) True) { True.Intro }, func(_ True, x A) { True.Intro })
}

@simp
theorem ImpTrue() (a -> True) <-> True {
	exact Iff.Mk(func(_ a -> True) { True.Intro }, func(_ True, x a) { True.Intro })
}
