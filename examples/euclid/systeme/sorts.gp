// Package systeme is the part of System E (Avigad, Dean, and Mumma, "A
// formal system for Euclid's Elements", 2009) that the propositions of
// book1 use, after SystemE of Elements-of-Euclid, ported from LeanEuclid
// (MIT). The sorts, relations, and inference rules are axioms; each rule
// keeps its Lean name in a comment.
package systeme

// The primitive sorts.

axiom Point() Type

axiom Line() Type

axiom Circle() Type

// Magnitudes. Lean takes them in ℝ; here they are an axiomatized linearly
// ordered field, enough for the metric inferences and for linarith.

axiom Real() Type

axiom realField() LinearOrderedField[Real]

instance RealField LinearOrderedField[Real] {
	Field:      realField.Field,
	LE:         realField.LE,
	LT:         realField.LT,
	LeRefl:     realField.LeRefl,
	LeTrans:    realField.LeTrans,
	LeAntisymm: realField.LeAntisymm,
	LeTotal:    realField.LeTotal,
	LtIffLe:    realField.LtIffLe,
	LeOrLt:     realField.LeOrLt,
	AddLeAdd:   realField.AddLeAdd,
	MulPos:     realField.MulPos,
	ZeroLtOne:  realField.ZeroLtOne,
}

// Len(a, b) is the length of the segment from a to b, Lean's |(a─b)|.
axiom Len(a, b Point) Real
