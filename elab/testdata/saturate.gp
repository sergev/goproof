package p

// saturate (§7.8): forward reasoning with @forward rules.

axiom Pt() Type

axiom (p Pt) Red(q Pt) Prop

axiom (p Pt) Blue(q Pt) Prop

axiom (p Pt) Green() Prop

// A chain of rules.
@forward
axiom RedBlue(p, q Pt, h p.Red(q)) q.Blue(p)

@forward
axiom BlueGreen(p, q Pt, h p.Blue(q)) p.Green()

theorem Chain(a, b Pt, h a.Red(b)) b.Green() { saturate }

// Conjunctions in hypotheses and targets; negation by introduction.
theorem Split(a, b Pt, h a.Red(b) && b.Red(a), n !a.Green()) a.Blue(b) && (b.Green() -> False) && !a.Red(b) {
	saturate
}

// Case splits on a derived disjunction.
@forward
axiom Order(p, q Pt, h p != q) p.Red(q) || q.Red(p)

theorem Cases(a, b Pt, h a != b) a.Green() || b.Green() { saturate }

// A variable that no premise determines ranges over the locals; ==
// premises are proved by rfl.
@forward
axiom SelfGreen(p, q Pt, h p == q) p.Green()

theorem Each(a, b Pt) a.Green() && b.Green() { saturate }

// A listed lemma, and a hypothesis that is a rule.
axiom Mark(p Pt) Prop

axiom MarkGreen(p Pt, h Mark(p)) p.Green()

theorem Listed(a Pt, h Mark(a)) a.Green() { saturate MarkGreen }

theorem Hypothesis(a Pt, h Mark(a), f forall(p Pt) Mark(p) -> p.Red(p)) a.Blue(a) { saturate }

// Arithmetic: comparisons proved and refuted by linarith over the facts,
// and != premises by refuting the equation.
axiom R() Type

axiom rf() LinearOrderedField[R]

instance RField LinearOrderedField[R] {
	Field:      rf.Field,
	LE:         rf.LE,
	LT:         rf.LT,
	LeRefl:     rf.LeRefl,
	LeTrans:    rf.LeTrans,
	LeAntisymm: rf.LeAntisymm,
	LeTotal:    rf.LeTotal,
	LtIffLe:    rf.LtIffLe,
	LeOrLt:     rf.LeOrLt,
	AddLeAdd:   rf.AddLeAdd,
	MulPos:     rf.MulPos,
	ZeroLtOne:  rf.ZeroLtOne,
}

axiom D(p, q Pt) R

@forward
axiom DSelf(p, q Pt, h p == q) D(p, q) == 0

@forward
axiom DPos(p, q Pt, h p.Red(q)) 0 < D(p, q)

@forward
axiom FarRed(p, q Pt, h 1 < D(p, q)) q.Red(p)

theorem Arith(a, b Pt, e 2 * D(a, b) == D(a, b) + 3) b.Red(a) { saturate }

@forward
axiom Apart(p, q Pt, h p != q) p.Blue(q)

theorem Refute(a, b Pt, h a.Red(b)) a.Blue(b) { saturate }

// Depth 0: no case splits.
theorem NoSplit(a, b Pt, h a.Red(b)) b.Blue(a) { saturate(depth: 0) }

// "..." holes are proved by saturate.
axiom Need(p Pt, h p.Green()) Mark(p)

theorem Holes(a, b Pt, h a.Red(b)) Mark(b) { exact Need(b, ...) }

#axioms Cases
#axioms Refute
