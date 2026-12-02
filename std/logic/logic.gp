// Package logic proves facts about the connectives, and declares
// propositional extensionality (spec §8.7).
package logic

// Equivalent propositions are equal.
axiom Propext[a, b Prop](h a <-> b) a == b

var (
	[u Level]
	[A Sort(u)]
	[a, b, c Prop]
)

// Equivalence is an equivalence relation.
theorem IffRefl(p Prop) p <-> p { rfl }

theorem (h a <-> b) Symm() b <-> a { exact Iff.Mk(h.mpr, h.mp) }

theorem (h1 a <-> b) Trans(h2 b <-> c) a <-> c {
	exact Iff.Mk(func(x a) { h2.mp(h1.mp(x)) }, func(z c) { h1.mpr(h2.mpr(z)) })
}

// Conjunction and disjunction are commutative and associative.
theorem AndComm() a && b <-> b && a {
	constructor
	intro {x, y}; exact And.Mk(y, x)
	intro {y, x}; exact And.Mk(x, y)
}

theorem AndAssoc() (a && b) && c <-> a && (b && c) {
	constructor
	intro {{x, y}, z}; exact And.Mk(x, And.Mk(y, z))
	intro {x, {y, z}}; exact And.Mk(And.Mk(x, y), z)
}

theorem OrComm() a || b <-> b || a {
	constructor
	intro h
	cases h {
	case Inl(x): right; exact x
	case Inr(y): left; exact y
	}
	intro h
	cases h {
	case Inl(y): right; exact y
	case Inr(x): left; exact x
	}
}

theorem OrAssoc() (a || b) || c <-> a || (b || c) {
	constructor
	intro h
	cases h {
	case Inl(h'):
		cases h' {
		case Inl(x): left; exact x
		case Inr(y): right; left; exact y
		}
	case Inr(z): right; right; exact z
	}
	intro h
	cases h {
	case Inl(x): left; left; exact x
	case Inr(h'):
		cases h' {
		case Inl(y): left; right; exact y
		case Inr(z): right; exact z
		}
	}
}

// Distributivity.
theorem AndOrDistrib() a && (b || c) <-> a && b || a && c {
	constructor
	intro {x, h}
	cases h {
	case Inl(y): left; exact And.Mk(x, y)
	case Inr(z): right; exact And.Mk(x, z)
	}
	intro h
	cases h {
	case Inl(p): exact And.Mk(p.left, Or.Inl(p.right))
	case Inr(p): exact And.Mk(p.left, Or.Inr(p.right))
	}
}

theorem OrAndDistrib() a || b && c <-> (a || b) && (a || c) {
	constructor
	intro h
	cases h {
	case Inl(x): exact And.Mk(Or.Inl(x), Or.Inl(x))
	case Inr(p): exact And.Mk(Or.Inr(p.left), Or.Inr(p.right))
	}
	intro {h1, h2}
	cases h1 {
	case Inl(x): left; exact x
	case Inr(y):
		cases h2 {
		case Inl(x): left; exact x
		case Inr(z): right; exact And.Mk(y, z)
		}
	}
}

// Negation.
theorem Mt(h a -> b, hnb !b) !a {
	intro x
	exact hnb(h(x))
}

theorem NotNotIntro(x a) !!a {
	intro n
	exact n(x)
}

theorem NotOr() !(a || b) <-> !a && !b {
	constructor
	intro n
	exact And.Mk(func(x a) { n(Or.Inl(x)) }, func(y b) { n(Or.Inr(y)) })
	intro {na, nb}
	intro h
	cases h {
	case Inl(x): exact na(x)
	case Inr(y): exact nb(y)
	}
}

theorem NotAndOfNotOr(h !a || !b) !(a && b) {
	intro {x, y}
	cases h {
	case Inl(na): exact na(x)
	case Inr(nb): exact nb(y)
	}
}

theorem NotIffNot(h a <-> b) !a <-> !b {
	constructor
	intro na; intro y; exact na(h.mpr(y))
	intro nb; intro x; exact nb(h.mp(x))
}

// True and False.
theorem NotFalse() !False {
	intro h
	exact h
}

theorem FalseElim(h False) a { exfalso; exact h }

theorem AndTrue() a && True <-> a {
	constructor
	intro {x, _}; exact x
	intro x; exact And.Mk(x, True.Intro)
}

theorem TrueAnd() True && a <-> a {
	constructor
	intro {_, x}; exact x
	intro x; exact And.Mk(True.Intro, x)
}

theorem OrFalse() a || False <-> a {
	constructor
	intro h
	cases h {
	case Inl(x): exact x
	case Inr(f): contradiction
	}
	intro x; left; exact x
}

theorem FalseOr() False || a <-> a {
	constructor
	intro h
	cases h {
	case Inl(f): contradiction
	case Inr(x): exact x
	}
	intro x; right; exact x
}

// Existentials.
theorem (h Exists[A, p]) Elim[p func(x A) Prop](f forall(x A) p(x) -> b) b {
	cases h {
	case Intro(w, hw): exact f(w, hw)
	}
}

theorem NotExists[p func(x A) Prop]() !(exists(x A) p(x)) <-> forall(x A) !p(x) {
	constructor
	intro n, x, hx
	exact n(Exists.Intro(x, hx))
	intro h, {x, hx}
	exact h(x, hx)
}

theorem ExistsImp[p, q func(x A) Prop](f forall(x A) p(x) -> q(x), h exists(x A) p(x)) exists(x A) q(x) {
	x, hx := h
	exact Exists.Intro(x, f(x, hx))
}

// By propositional extensionality, equivalent propositions are equal, so
// that rewrite can replace one with the other.
theorem EqTrue(x a) a == True {
	exact Propext(Iff.Mk(func(_ a) { True.Intro }, func(_ True) { x }))
}

theorem EqFalse(n !a) a == False {
	exact Propext(Iff.Mk(n, func(f False) { FalseElim(f) }))
}

theorem AndTrueEq() (a && True) == a {
	rewrite AndTrue
}

theorem AndCommEq() (a && b) == (b && a) {
	rewrite AndComm
}

// Function extensionality, from the soundness of quotients (§8.7):
// functions that agree everywhere are equal.
theorem Funext[v Level, B func(x A) Sort(v), f, g func(x A) B(x)](h forall(x A) f(x) == g(x)) f == g {
	eqv := func(f1, g1 func(x A) B(x)) { forall(x A) f1(x) == g1(x) }
	app := func(q Quot(eqv)) {
		func(x A) {
			Quot.Lift(func(k func(x A) B(x)) { k(x) }, func(k1, k2 func(x A) B(x), e eqv(k1, k2)) { e(x) }, q)
		}
	}
	exact CongrArg(app, Quot.Sound[r: eqv](h))
}
