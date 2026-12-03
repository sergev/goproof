// Package book1 is Book I of Euclid's Elements, after Elements/Book1 of
// Elements-of-Euclid, in the axioms of System E.
package book1

import . "euclid/systeme"

// Proposition 1: on a given finite straight line, to construct an
// equilateral triangle.
//
//	theorem proposition_1 : ∀ (a b : Point) (AB : Line),
//	  distinctPointsOnLine a b AB →
//	  ∃ c : Point, |(c─a)| = |(a─b)| ∧ |(c─b)| = |(a─b)| ∧ ¬(c.onLine AB)
theorem Proposition1(a, b Point, AB Line, h DistinctPointsOnLine(a, b, AB)) exists(c Point) Len(c, a) == Len(a, b) && Len(c, b) == Len(a, b) && !OnLine(c, AB) {
	ha, hb, hab := h
	// The circle BCD, with centre a through b, and ACE, with centre b
	// through a. They meet at c.
	BCD, ha1, hb1 := CircleFromPoints(a, b, hab)
	ACE, hb2, ha2 := CircleFromPoints(b, a, func(e b == a) { hab(Eq.Symm(e)) })
	meet := IntersectionCircleCircle2(b, a, BCD, ACE, hb1, CenterInsideCircle(a, BCD, ha1), CenterInsideCircle(b, ACE, hb2), ha2)
	c, hc1, hc2 := IntersectionCircles(BCD, ACE, meet)
	exists c
	// Radii: ca == ab and cb == ab.
	r1 := PointOnCircleOnlyif(a, b, c, BCD, ha1, hb1, hc1)
	r2 := PointOnCircleOnlyif(b, a, c, ACE, hb2, ha2, hc2)
	s1 := SegmentSymmetric(c, a)
	s2 := SegmentSymmetric(c, b)
	s3 := SegmentSymmetric(b, a)
	constructor
	linarith
	constructor
	linarith
	// c is not on AB: else one of a, b, c is between the others, and one
	// side is the sum of the other two, though all are equal and positive.
	intro hc
	var ne Real(0) != Len(a, b) = func(e Real(0) == Len(a, b)) { hab(ZeroSegmentIf(a, b, Eq.Symm(e))) }
	pos := LtOfLeNe(Real(0), Len(a, b), SegmentGteZero(a, b), ne)
	var hca c != a = proof { intro e; linarith ZeroSegmentOnlyif(c, a, e) }
	var hcb c != b = proof { intro e; linarith ZeroSegmentOnlyif(c, b, e) }
	cases BetweenPoints(a, b, c, AB, hab, func(e b == c) { hcb(Eq.Symm(e)) }, hca, ha, hb, hc) {
	case Inl(h1):
		linarith BetweenIf(a, b, c, h1)
	case Inr(h2):
		cases h2 {
		case Inl(h3): linarith BetweenIf(b, a, c, h3)
		case Inr(h4): linarith BetweenIf(a, c, b, h4)
		}
	}
}

// Proposition 1′: the triangle can be constructed on the side of AB
// opposite a given point x.
//
//	theorem proposition_1' : ∀ (a b x : Point) (AB : Line),
//	  distinctPointsOnLine a b AB ∧ ¬(x.onLine AB) →
//	  ∃ c : Point, |(c─a)| = |(a─b)| ∧ |(c─b)| = |(a─b)| ∧ (c.opposingSides x AB)
theorem Proposition1'(a, b, x Point, AB Line, h DistinctPointsOnLine(a, b, AB), hx !OnLine(x, AB)) exists(c Point) Len(c, a) == Len(a, b) && Len(c, b) == Len(a, b) && OpposingSides(c, x, AB) {
	ha, hb, hab := h
	BCD, ha1, hb1 := CircleFromPoints(a, b, hab)
	ACE, hb2, ha2 := CircleFromPoints(b, a, func(e b == a) { hab(Eq.Symm(e)) })
	meet := IntersectionCircleCircle2(b, a, BCD, ACE, hb1, CenterInsideCircle(a, BCD, ha1), CenterInsideCircle(b, ACE, hb2), ha2)
	c, hc1, hc2, opp := IntersectionOppositeSide(BCD, ACE, x, a, b, AB, meet, ha1, hb2, ha, hb, hx)
	exists c
	r1 := PointOnCircleOnlyif(a, b, c, BCD, ha1, hb1, hc1)
	r2 := PointOnCircleOnlyif(b, a, c, ACE, hb2, ha2, hc2)
	s1 := SegmentSymmetric(c, a)
	s2 := SegmentSymmetric(c, b)
	s3 := SegmentSymmetric(b, a)
	exact {proof { linarith }, proof { linarith }, opp}
}

#axioms Proposition1
#axioms Proposition1'
