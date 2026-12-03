// Package book1 is Book I of Euclid's Elements, after Elements/Book1 of
// Elements-of-Euclid, in the axioms of System E.
package book1

import . "euclid/systeme"

// Proposition 1: on a given finite straight line, to construct an
// equilateral triangle. In Lean:
//
//	theorem proposition_1 : ∀ (a b : Point) (AB : Line),
//	  distinctPointsOnLine a b AB →
//	  ∃ c : Point, |(c─a)| = |(a─b)| ∧ |(c─b)| = |(a─b)| ∧ ¬(c.onLine AB) :=
//	by
//	  euclid_intros
//	  euclid_apply circle_from_points a b as BCD
//	  euclid_apply circle_from_points b a as ACE
//	  euclid_apply intersection_circles BCD ACE as c
//	  use c
//	  euclid_finish
//
// The constructions name their points and circles, "..." leaves their
// hypotheses to be proved and names their facts, and saturate derives
// the rest, as euclid_finish does.
theorem Proposition1(
	a, b Point,
	AB Line,
	h DistinctPointsOnLine(a, b, AB),
) exists(c Point) Len(c, a) == Len(a, b) &&
	Len(c, b) == Len(a, b) &&
	!c.OnLine(AB) {
	BCD, ... := CircleFromPoints(a, b, ...)
	ACE, ... := CircleFromPoints(b, a, ...)
	c, ... := IntersectionCircles(BCD, ACE, ...)
	exists c
	saturate
}

// Proposition 1′: the triangle can be constructed on the side of AB
// opposite a given point x.
//
//	theorem proposition_1' : ∀ (a b x : Point) (AB : Line),
//	  distinctPointsOnLine a b AB ∧ ¬(x.onLine AB) →
//	  ∃ c : Point, |(c─a)| = |(a─b)| ∧ |(c─b)| = |(a─b)| ∧ (c.opposingSides x AB)
theorem Proposition1'(
	a, b, x Point,
	AB Line,
	h DistinctPointsOnLine(a, b, AB),
	hx !x.OnLine(AB),
) exists(c Point) Len(c, a) == Len(a, b) &&
	Len(c, b) == Len(a, b) &&
	c.OpposingSides(x, AB) {
	BCD, ... := CircleFromPoints(a, b, ...)
	ACE, ... := CircleFromPoints(b, a, ...)
	c, ... := IntersectionOppositeSide(BCD, ACE, x, a, b, AB, ...)
	exists c
	saturate
}

#axioms Proposition1
#axioms Proposition1'
