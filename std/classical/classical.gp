// Package classical declares the axiom of choice, and proves excluded
// middle from it (spec §8.7).
package classical

import "std/logic"

// A nonempty type has an element.
axiom Choice[u Level, A Sort(u)](h Nonempty[A]) A

var (
	[u Level]
	[A Sort(u)]
	[p func(x A) Prop]
)

// A witness with its property, chosen.
func IndefiniteDescription(h exists(x A) p(x)) PSigma[A, p] {
	Choice(
		switch h {
		case Intro(w, hw): Nonempty.Intro(PSigma.Mk(w, hw))
		},
	)
}

// An element with the property, chosen.
func Choose(h exists(x A) p(x)) A { IndefiniteDescription(h).fst }

// The element chosen has the property.
theorem ChooseSpec(h exists(x A) p(x)) p(Choose(h)) {
	exact IndefiniteDescription(h).snd
}

// A function from a total relation, chosen.
theorem Skolem[v Level, B Sort(v), r func(x A, y B) Prop](h forall(x A) exists(y B) r(x, y)) exists(f func(x A) B) forall(x A) r(x, f(x)) {
	exact Exists.Intro(func(x A) { Choose(h(x)) }, func(x A) { ChooseSpec(h(x)) })
}

// Equal properties choose the same element: proofs of existence are equal
// (§8.3).
theorem chooseEq[p1, p2 func(x A) Prop](h p1 == p2, e1 exists(x A) p1(x), e2 exists(x A) p2(x)) Choose(e1) == Choose(e2) {
	exact switch h {
	case Refl: Eq.Refl
	}
}

// Excluded middle, by Diaconescu's argument: from Choice, Propext, and
// function extensionality (std/logic).
theorem Em(q Prop) q || !q {
	u := Choose[Prop, func(x Prop) { x == True || q }](Exists.Intro(True, Or.Inl(Eq.Refl)))
	v := Choose[Prop, func(x Prop) { x == False || q }](Exists.Intro(False, Or.Inl(Eq.Refl)))
	var hu u == True || q = ChooseSpec[Prop, func(x Prop) { x == True || q }](Exists.Intro(True, Or.Inl(Eq.Refl)))
	var hv v == False || q = ChooseSpec[Prop, func(x Prop) { x == False || q }](Exists.Intro(False, Or.Inl(Eq.Refl)))
	// Either u and v differ, or q holds.
	var differ u != v || q = proof {
		cases hu {
		case Inr(hq): right; exact hq
		case Inl(ut):
			cases hv {
			case Inr(hq): right; exact hq
			case Inl(vf):
				left
				intro e
				rewrite ut, vf at e
				rewrite <-e
				exact True.Intro
			}
		}
	}
	// If q holds, the two predicates are equal, and so are u and v.
	var same q -> u == v = proof {
		intro hq
		var hp func(x Prop) { x == True || q } == func(x Prop) { x == False || q } = proof {
			apply logic.Funext
			intro x
			exact logic.Propext(Iff.Mk(func(_ x == True || q) { Or.Inr(hq) }, func(_ x == False || q) { Or.Inr(hq) }))
		}
		exact chooseEq(hp, Exists.Intro(True, Or.Inl(Eq.Refl)), Exists.Intro(False, Or.Inl(Eq.Refl)))
	}
	cases differ {
	case Inl(ne): right; intro hq; exact ne(same(hq))
	case Inr(hq): left; exact hq
	}
}

// Proof by contradiction.
theorem ByContradiction[q Prop](h !q -> False) q {
	cases Em(q) {
	case Inl(x): exact x
	case Inr(n): exfalso; exact h(n)
	}
}

// Double negation.
theorem NotNot[q Prop](h !!q) q { exact ByContradiction(h) }

// Every proposition is decidable, classically, so if takes any condition
// in a package that imports std/classical. Priority 0 keeps the prelude's
// decisions first; one by Choice does not compute.
@priority(0)
instance PropDecidable[q Prop] Decidable[q] {
	Choice(
		switch Em(q) {
		case Inl(h): Nonempty.Intro(Decidable.IsTrue(h))
		case Inr(h): Nonempty.Intro(Decidable.IsFalse(h))
		},
	),
}
