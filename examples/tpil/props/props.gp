// Theorem Proving in Lean 4, chapter "Propositions and Proofs".
package props

import (
	"std/classical"
)

// Propositions as types: an implication is a function type.
func Implies(p, q Prop) Prop { p -> q }

#check Implies

// Working with propositions as types.

theorem T1[p, q Prop](hp p, hq q) p {
	exact hp
}

var [p, q, r, s Prop]

#check func(p, q Prop) { T1[p, q] }
#check func(r, s Prop) { T1[r, s] }
#check func(r, s Prop) { T1[r -> s, s -> r] }

theorem T2(h1 q -> r, h2 p -> q) p -> r {
	exact func(h3 p) { h1(h2(h3)) }
}

// Conjunction.

theorem AndIntro(hp p, hq q) p && q {
	exact And{hp, hq}
}

theorem AndLeft(h p && q) p {
	exact h.left
}

theorem AndSwapTerm(h p && q) q && p {
	exact {h.right, h.left}
}

// Extra elements of an anonymous constructor nest into the last field.
theorem AndNest(h p && q) q && p && q {
	exact {h.right, h.left, h.right}
}

// Disjunction: Or.Elim of the book is a switch.

theorem OrIntroLeft(hp p) p || q {
	exact Or.Inl(hp)
}

theorem OrSwapTerm(h p || q) q || p {
	exact switch h {
	case Inl(hp): Or.Inr(hp)
	case Inr(hq): Or.Inl(hq)
	}
}

// Negation and falsity.

theorem ModusTollens(hpq p -> q, hnq !q) !p {
	exact func(hp p) { hnq(hpq(hp)) }
}

theorem Absurd(hp p, hnp !p) q {
	exact switch hnp(hp) {}
}

theorem Absurd2(hnp !p, hq q, hqp q -> p) r {
	exact Absurd(hqp(hq), hnp)
}

// Logical equivalence.

theorem AndSwap() p && q <-> q && p {
	exact Iff{
		func(h p && q) { And{h.right, h.left} },
		func(h q && p) { And{h.right, h.left} },
	}
}

#check func(p, q Prop) { AndSwap[p, q] }

theorem UseAndSwap(h p && q) q && p {
	exact AndSwap.mp(h)
}

// Introducing auxiliary subgoals: have is a local definition, suffices a
// show of the remaining goal.

theorem HaveDemo(h p && q) q && p {
	hp := h.left
	hq := h.right
	exact {hq, hp}
}

theorem SufficesDemo(h p && q) q && p {
	hp := h.left
	apply func(hq q) { And{hq, hp} }
	show q
	exact h.right
}

// Classical logic: Em is excluded middle.

#check classical.Em

theorem Dne(h !!p) p {
	exact switch classical.Em(p) {
	case Inl(hp):  hp
	case Inr(hnp): Absurd(hnp, h)
	}
}

// byContradiction
theorem DneByContradiction(h !!p) p {
	exact classical.ByContradiction(func(h1 !p) { h(h1) })
}

theorem NotAndOr(h !(p && q)) !p || !q {
	exact switch classical.Em(p) {
	case Inl(hp):  Or.Inr(func(hq q) { h({hp, hq}) })
	case Inr(hnp): Or.Inl(hnp)
	}
}

// Examples of propositional validity.

theorem Distrib() p && (q || r) <-> (p && q) || (p && r) {
	exact Iff{
		func(h p && (q || r)) {
			hp := h.left
			switch h.right {
			case Inl(hq): Or.Inl(And{hp, hq})
			case Inr(hr): Or.Inr(And{hp, hr})
			}
		},
		func(h p && q || p && r) {
			switch h {
			case Inl(hpq): And{hpq.left, Or.Inl(hpq.right)}
			case Inr(hpr): And{hpr.left, Or.Inr(hpr.right)}
			}
		},
	}
}

// An example that requires classical reasoning.
theorem NotAndNot(h !(p && !q)) p -> q {
	exact func(hp p) {
		switch classical.Em(q) {
		case Inl(hq):  hq
		case Inr(hnq): Absurd(And{hp, hnq}, h)
		}
	}
}
