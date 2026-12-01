package examples

import "std/classical"

var [P, Q, R Prop]

// Conjunction: fields and anonymous constructors.
theorem AndSwap(h P && Q) Q && P {
    exact {h.right, h.left}
}

// Disjunction: case analysis.
theorem OrSwap(h P || Q) Q || P {
    cases h {
    case Inl(hp): right; exact hp
    case Inr(hq): left; exact hq
    }
}

// Implication is a function type.
theorem ModusPonens(hpq P -> Q, hp P) Q {
    exact hpq(hp)
}

theorem ImpTrans(hpq P -> Q, hqr Q -> R) P -> R {
    intro hp
    exact hqr(hpq(hp))
}

// !P unfolds to P -> False.
theorem NotNot(hp P) !!P {
    intro hnp
    exact hnp(hp)
}

theorem AndOrDistrib(h P && (Q || R)) (P && Q) || (P && R) {
    hp, hqr := h
    cases hqr {
    case Inl(hq): left; exact {hp, hq}
    case Inr(hr): right; exact {hp, hr}
    }
}

// Iff: one goal per direction, each handled in a focus block.
theorem AndComm() P && Q <-> Q && P {
    constructor
    { intro h; exact AndSwap(h) }
    { intro h; exact AndSwap(h) }
}

theorem FalseElim(h False) P {
    contradiction
}

// A structure in Prop, equivalent to And.
type Both[a, b Prop] struct Prop {
    first  a
    second b
}

theorem BothOfAnd(h P && Q) Both[P, Q] {
    exact {h.left, h.right}
}

// Quantifiers. Destructuring takes a nested existential apart.
theorem ExistsSwap[A, B Type, p func(A, B) Prop](h exists(a A, b B) p(a, b)) exists(b B, a A) p(a, b) {
    a, b, hab := h
    exists b, a
    exact hab
}

// A witness given as a term: an anonymous constructor.
theorem ExistsTerm() exists(n Nat) add(n, n) == 4 {
    exact {2, proof { rfl }}
}

// Classical reasoning, with excluded middle from std/classical.
theorem DoubleNeg(h !!P) P {
    cases classical.Em(P) {
    case Inl(hp):  exact hp
    case Inr(hnp): contradiction
    }
}

// A type alias, and a predicate on sets defined with forall.
type Set[A Type] = func(A) Prop

func subset[A Type](s, t Set[A]) Prop {
    forall(x A) s(x) -> t(x)
}

theorem SubsetRefl[A Type](s Set[A]) subset(s, s) {
    intro x, hx
    exact hx
}

#check AndOrDistrib
