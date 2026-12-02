// Theorem Proving in Lean 4, "Propositions and Proofs", exercises.
package props

import "std/classical"

var [p, q, r Prop]

// Commutativity of && and ||.

theorem ExAndComm() p && q <-> q && p {
	constructor
	{ intro {hp, hq}; exact {hq, hp} }
	{ intro {hq, hp}; exact {hp, hq} }
}

theorem ExOrComm() p || q <-> q || p {
	constructor
	all {
		intro h
		cases h {
		case Inl(h): right; exact h
		case Inr(h): left; exact h
		}
	}
}

// Associativity of && and ||.

theorem ExAndAssoc() (p && q) && r <-> p && (q && r) {
	constructor
	{ intro {{hp, hq}, hr}; exact {hp, hq, hr} }
	{ intro {hp, hq, hr}; exact {{hp, hq}, hr} }
}

theorem ExOrAssoc() (p || q) || r <-> p || (q || r) {
	constructor
	{
		intro h
		cases h {
		case Inl(hpq):
			cases hpq {
			case Inl(hp): left; exact hp
			case Inr(hq): right; left; exact hq
			}
		case Inr(hr): right; right; exact hr
		}
	}
	{
		intro h
		cases h {
		case Inl(hp): left; left; exact hp
		case Inr(hqr):
			cases hqr {
			case Inl(hq): left; right; exact hq
			case Inr(hr): right; exact hr
			}
		}
	}
}

// Distributivity.

theorem ExAndOrDistrib() p && (q || r) <-> (p && q) || (p && r) {
	constructor
	{
		intro {hp, hqr}
		cases hqr {
		case Inl(hq): left; exact {hp, hq}
		case Inr(hr): right; exact {hp, hr}
		}
	}
	{
		intro h
		cases h {
		case Inl(h): exact {h.left, Or.Inl(h.right)}
		case Inr(h): exact {h.left, Or.Inr(h.right)}
		}
	}
}

theorem ExOrAndDistrib() p || (q && r) <-> (p || q) && (p || r) {
	constructor
	{
		intro h
		cases h {
		case Inl(hp): exact {Or.Inl(hp), Or.Inl(hp)}
		case Inr(h):  exact {Or.Inr(h.left), Or.Inr(h.right)}
		}
	}
	{
		intro {hpq, hpr}
		cases hpq {
		case Inl(hp): left; exact hp
		case Inr(hq):
			cases hpr {
			case Inl(hp): left; exact hp
			case Inr(hr): right; exact {hq, hr}
			}
		}
	}
}

// Other properties.

theorem ExCurry() (p -> (q -> r)) <-> (p && q -> r) {
	constructor
	{ intro f, {hp, hq}; exact f(hp, hq) }
	{ intro f, hp, hq; exact f({hp, hq}) }
}

theorem ExOrImp() ((p || q) -> r) <-> (p -> r) && (q -> r) {
	constructor
	{
		intro f
		exact {func(hp p) { f(Or.Inl(hp)) }, func(hq q) { f(Or.Inr(hq)) }}
	}
	{
		intro {f, g}, h
		cases h {
		case Inl(hp): exact f(hp)
		case Inr(hq): exact g(hq)
		}
	}
}

theorem ExNotOr() !(p || q) <-> !p && !q {
	constructor
	{
		intro h
		exact {func(hp p) { h(Or.Inl(hp)) }, func(hq q) { h(Or.Inr(hq)) }}
	}
	{
		intro {hnp, hnq}, h
		cases h {
		case Inl(hp): exact hnp(hp)
		case Inr(hq): exact hnq(hq)
		}
	}
}

theorem ExNotOrNot(h !p || !q) !(p && q) {
	intro {hp, hq}
	cases h {
	case Inl(hnp): exact hnp(hp)
	case Inr(hnq): exact hnq(hq)
	}
}

theorem ExNotAndNot() !(p && !p) {
	intro {hp, hnp}
	exact hnp(hp)
}

theorem ExAndNotImp(h p && !q) !(p -> q) {
	intro f
	exact h.right(f(h.left))
}

theorem ExNotImp(hnp !p) p -> q {
	intro hp
	contradiction
}

theorem ExNotOrImp(h !p || q) p -> q {
	intro hp
	cases h {
	case Inl(hnp): contradiction
	case Inr(hq):  exact hq
	}
}

theorem ExOrFalse() p || False <-> p {
	constructor
	{
		intro h
		cases h {
		case Inl(hp): exact hp
		case Inr(f):  contradiction
		}
	}
	{ intro hp; left; exact hp }
}

theorem ExAndFalse() p && False <-> False {
	constructor
	{ intro {_, f}; exact f }
	{ intro f; contradiction }
}

theorem ExContrapos(f p -> q) !q -> !p {
	intro hnq, hp
	exact hnq(f(hp))
}

// Classical exercises.

theorem ExImpOr(f p -> q || r) (p -> q) || (p -> r) {
	cases classical.Em(p) {
	case Inl(hp):
		cases f(hp) {
		case Inl(hq): left; intro _; exact hq
		case Inr(hr): right; intro _; exact hr
		}
	case Inr(hnp): left; intro hp; contradiction
	}
}

theorem ExNotAnd(h !(p && q)) !p || !q {
	cases classical.Em(p) {
	case Inl(hp):  right; intro hq; exact h({hp, hq})
	case Inr(hnp): left; exact hnp
	}
}

theorem ExNotImpAnd(h !(p -> q)) p && !q {
	cases classical.Em(p) {
	case Inl(hp):
		constructor
		{ exact hp }
		{ intro hq; exact h(func(_ p) { hq }) }
	case Inr(hnp):
		exfalso
		apply h
		intro hp
		contradiction
	}
}

theorem ExImpNotOr(f p -> q) !p || q {
	cases classical.Em(p) {
	case Inl(hp):  right; exact f(hp)
	case Inr(hnp): left; exact hnp
	}
}

theorem ExContraposRev(f !q -> !p) p -> q {
	intro hp
	cases classical.Em(q) {
	case Inl(hq):  exact hq
	case Inr(hnq): exact switch f(hnq, hp) {}
	}
}

theorem ExEm() p || !p {
	exact classical.Em(p)
}

theorem Peirce() ((p -> q) -> p) -> p {
	intro f
	cases classical.Em(p) {
	case Inl(hp):  exact hp
	case Inr(hnp): apply f; intro hp; contradiction
	}
}

// Excluded middle from double negation elimination, without classical:
// the hypothesis dne replaces the axiom.
theorem EmOfDne(dne forall(a Prop) !!a -> a, a Prop) a || !a {
	apply dne
	intro h
	apply h
	right
	intro ha
	exact h(Or.Inl(ha))
}

// The other direction, intuitionistically: !!(a || !a) always holds.
theorem NotNotEm(a Prop) !!(a || !a) {
	intro h
	exact h(Or.Inr(func(ha a) { h(Or.Inl(ha)) }))
}
