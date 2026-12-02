// errorcheck

package p

var [P, Q Prop]

// §7.1: goals left at the end of a block.
theorem unsolved(hp P) P {
	exact proof {
	} // ERROR "unsolved goals"
}

// §7.1: a tactic with no goals left.
theorem noGoals(hp P) P {
	exact hp
	exact hp // ERROR "no goals"
}

// §5.13: a proof needs its statement.
#check proof { exact True.Intro } // ERROR "cannot infer what the proof proves"

// An error in a term of a tactic.
theorem wrong(hp P) Q {
	exact hp // ERROR "type mismatch"
}

// §7.4: rfl on terms that are not definitionally equal.
theorem notRfl(n Nat) n + 0 == 0 + n {
	rfl // ERROR "not definitionally equal"
}

// §7.4: apply with a conclusion that does not match.
theorem applyMismatch(hp P) Q {
	apply hp // ERROR "cannot apply"
}

// §7.4: intro on a target with no parameters.
theorem introTooMany(hp P) P {
	intro x // ERROR "nothing to introduce"
}

// §7.4: show with a different target.
theorem showMismatch(n Nat) n == n {
	show n == 0 // ERROR "not definitionally equal"
}

// §7.4: revert of a name that is not in the context.
theorem revertMissing(n Nat) n == n {
	revert m // ERROR "not in the context"
}

// §7.4: assumption without a matching hypothesis.
theorem noAssumption(hp P) Q {
	assumption // ERROR "no hypothesis"
}

// §7.1: goals left at the end of the block, listed.
theorem unsolvedBoth(hp P, hq Q) P && Q {
	constructor
	exact hp
} // ERROR "unsolved goals"

// §7.4: contradiction with a consistent context.
theorem noContradiction(hp P) Q {
	contradiction // ERROR "no contradiction"
}

// §7.4: exists with a witness of the wrong type.
theorem existsWrong() exists(n Nat) n == n {
	exists true // ERROR "type mismatch"
}

// §7.4: left on a type that does not have two constructors.
theorem leftWrong(hp P) P {
	left // ERROR "two constructors"
}

// §7.4: constructor when none matches.
type Even inductive(n Nat) Prop {
	Zero            : Even(0)
	Step(h Even(n)) : Even(n + 2)
}

var [n Nat]

theorem noCtor() Even(1) {
	constructor // ERROR "no constructor"
}

// §7.4: rewrite with a left-hand side that does not occur.
theorem rewriteMiss(a, b Nat, h a == b) b == b {
	rewrite h // ERROR "did not find"
}

// A rule that is not an equation.
theorem rewriteNotEq(hp P) P {
	rewrite hp // ERROR "not an equation"
}

// §7.4: unfold of a name that does not occur.
func double(m Nat) Nat { m + m }

theorem unfoldMissing(m Nat) m == m {
	unfold double // ERROR "does not occur"
}

// §7.5: a case block must list every possible constructor...
theorem casesMissing(h P || Q) Q || P {
	cases h { // ERROR "missing case Inr"
	case Inl(hp): right; exact hp
	}
}

// ...and only possible ones.
theorem casesImpossible(h Even(1)) P {
	cases h {
	case Zero: contradiction // ERROR "impossible"
	}
}

// A clause that leaves its goal.
theorem casesOpen(h P || Q) Q || P {
	cases h {
	case Inl(hp): right // ERROR "unsolved goals in case Inl"
	case Inr(hq): left; exact hq
	}
}

// §7.5: induction needs a variable of an inductive type.
theorem inductionProp(hp P) P {
	induction hp // ERROR "not an inductive type"
}

// Every case is needed.
theorem inductionMissing(m Nat) m == m {
	induction m { // ERROR "missing case Succ"
	case Zero: rfl
	}
}

// §7.6: a calc step with a proof of the wrong relation.
theorem calcMismatch(a, b, c Nat, h1 a == b, h2 b == c) a == c {
	calc {
		a == b : h1
		_ == c : h1 // ERROR "type mismatch"
	}
}

// A chain without a Trans instance.
theorem calcIff(h P <-> Q, h2 Q <-> P) P <-> P {
	calc {
		P <-> Q : h
		_ <-> P : h2 // ERROR "calc: cannot chain Iff with Iff: no instance of Trans"
	}
}

// §7.7: a focus block must close its goal.
theorem focusOpen(hp P, hq Q) P && Q {
	constructor
	{
		exfalso
	} // ERROR "unsolved goals"
	exact hq
}

// all fails if the block fails on any goal.
theorem allFails(hp P) P && Q {
	constructor
	all { exact hp } // ERROR "type mismatch"
}

// §7.4: rewriting with an equivalence needs Propext, of std/logic.
theorem rewriteIff(h P <-> Q, hq Q) P {
	rewrite h // ERROR "needs the axiom Propext"
}

// decide.
theorem decideFalse() 3 < 2 {
	decide // ERROR "decide: 3 < 2 is false"
}

theorem decideOpen(k Nat) k < k + 1 {
	decide // ERROR "decide: the decision of k < k \+ 1 does not evaluate: it depends on k"
}

axiom opaqueNat() Nat

theorem decideAxiom() opaqueNat == opaqueNat {
	decide // ERROR "does not evaluate to true or false: it stops at an axiom"
}

theorem decideProp(p Prop) p {
	decide // ERROR "decide: p is not decidable: no instance of Decidable\[p\]"
}

// §7.5: if needs a decidable condition.
theorem ifUndecidable(f func(n Nat) Prop) P -> P {
	if h := f(0) { // ERROR "if: f.0. is not a decidable proposition"
		intro x; exact x
	} else {
		intro x; exact x
	}
}

// §7.5: each branch closes its goal.
theorem ifOpen(a Nat) a == a && a == a {
	if h := a == 0 {
		constructor
	} else { // ERROR "unsolved goals in the then branch of if"
		rfl
	}
}
