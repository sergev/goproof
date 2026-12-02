// errorcheck

package p

var [P, Q Prop]

type Even inductive(n Nat) Prop {
	Zero            : Even(0)
	Step(h Even(n)) : Even(n + 2)
}

// §7.1: goals left at the end of the block.
theorem unsolved(hp P, hq Q) P && Q {
	constructor
	exact hp
} // ERROR "unsolved goals"

// §7.1: a tactic with no goals left.
theorem noGoals(hp P) P {
	exact hp
	exact hp // ERROR "no goals"
}

// §7.4: rfl on terms that are not definitionally equal.
theorem notRfl(n Nat) n + 0 == 0 + n {
	rfl // ERROR "not definitionally equal"
}

// §7.4: rewrite with a left-hand side that does not occur.
theorem rewriteMiss(a, b Nat, h a == b) b == b {
	rewrite h // ERROR "did not find"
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

// §7.4: unfold of a name that does not occur.
func double(n Nat) Nat { n + n }

theorem unfoldMissing(n Nat) n == n {
	unfold double // ERROR "does not occur"
}

// §7.4: revert of a name that is not in the context.
theorem revertMissing(n Nat) n == n {
	revert m // ERROR "not in the context"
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

// §7.5: induction needs a variable of an inductive type.
theorem inductionProp(hp P) P {
	induction hp // ERROR "not an inductive type"
}

// §7.6: a calc step with a proof of the wrong relation.
theorem calcMismatch(a, b, c Nat, h1 a == b, h2 b == c) a == c {
	calc {
		a == b : h1
		_ == c : h1 // ERROR "type mismatch"
	}
}

// §7.4: clear only names in the context, and nothing may depend on them.
theorem clearUnknown(hp P) P {
	clear hq // ERROR "hq is not in the context"
	exact hp
}

theorem clearDep(n Nat, h n > 0) n > 0 {
	clear n // ERROR "h depends on n"
	exact h
}

theorem clearTarget(n Nat) n == n {
	clear n // ERROR "the target depends on n"
	rfl
}

// §7.4: rename to a name not in the context.
theorem renameTaken(hp P, hq Q) P {
	rename hp as hq // ERROR "hq is already in the context"
	exact hp
}

// §7.4: specialize applies a hypothesis.
theorem specializeNotHyp(hp P) P {
	specialize Nat.Succ(1) // ERROR "an application h\(a, …\) of a hypothesis"
	exact hp
}

theorem specializeIllTyped(f forall(n Nat) n == n) 1 == 1 {
	specialize f(true) // ERROR "type mismatch"
	exact f
}

// §7.4: generalize a term of the target, under a new name.
theorem generalizeMissing(n Nat) n == n {
	generalize n + 1 == m // ERROR "does not occur in the target"
	rfl
}

theorem generalizeTaken(n Nat) n + 1 == n + 1 {
	generalize n + 1 == n // ERROR "n is already in the context"
	rfl
}

// §7.4: subst needs an equation with a variable on one side, not on the
// other.
theorem substNoVar(a Nat, h a + 1 == 2) a == 1 {
	subst h // ERROR "neither side"
	omega
}

theorem substOccurs(a Nat, h a == a + 0) a == a {
	subst h // ERROR "neither side"
	rfl
}

theorem substNoEq(a Nat, ha a > 0) a > 0 {
	subst a // ERROR "no hypothesis is an equation about a"
	exact ha
}

// §7.4: injection needs an equation between constructors.
theorem injectionNotCtor(f func(Nat) Nat, a, b Nat, h f(a) == f(b)) a == b {
	injection h // ERROR "not an equation between constructor applications"
}

theorem injectionNames(m, n Nat, h Nat.Succ(m) == Nat.Succ(n)) m == n {
	injection h as h1, h2 // ERROR "2 names, but 1 equation$"
}

// §7.4: funext needs std/logic, and an equation between functions.
theorem funextNoLogic(f, g func(Nat) Nat, h forall(x Nat) f(x) == g(x)) f == g {
	funext x // ERROR "needs the theorem Funext of std/logic"
	exact h(x)
}

// §7.5: induction using needs an eliminator whose type ends in motive(x).
theorem notElim(n Nat) n + 0 == n { omega }

theorem usingNotElim(n Nat) n == n {
	induction n using notElim // ERROR "does not end in motive\(x\)"
}

theorem boolRec[motive func(b Bool) Prop](t motive(true), f motive(false), b Bool) motive(b) {
	cases b {
	case true:  exact t
	case false: exact f
	}
}

theorem usingWrongType(n Nat) n == n {
	induction n using boolRec // ERROR "major premise of boolRec has type Bool, but n has type Nat"
}

// §7.8: at * fails only if nothing changes.
theorem rewriteNowhere(a, b, c Nat, h a == b, hc c > 0) c > 0 {
	rewrite h at * // ERROR "applies nowhere"
	exact hc
}

theorem simpNowhere(p Prop, h p) p {
	simp at * // ERROR "simp made no progress"
	exact h
}

func id(n Nat) Nat { n }

theorem unfoldNowhere(a Nat, h a > 0) a > 0 {
	unfold id at * // ERROR "id does not occur anywhere"
	exact h
}

theorem unfoldNotTarget(a Nat, h id(a) > 0) a > 0 {
	unfold id at |- // ERROR "id does not occur in the target"
	exact h
}
