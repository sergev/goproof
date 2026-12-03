package systeme

// The inference rules used. Lean's conjunctions of hypotheses are
// separate parameters. The rules that conclude facts are @forward, for
// saturate; the constructions, which conclude exists, are not.

// Constructions.

// circle_from_points
axiom CircleFromPoints(a, b Point, h a != b) exists(C Circle) a.IsCentre(C) && b.OnCircle(C)

// intersection_circles
axiom IntersectionCircles(
	C1, C2 Circle,
	h C1.IntersectsCircle(C2),
) exists(a Point) a.OnCircle(C1) && a.OnCircle(C2)

// intersection_opposite_side
axiom IntersectionOppositeSide(
	C1, C2 Circle,
	b, c, d Point,
	L Line,
	h1 C1.IntersectsCircle(C2),
	h2 c.IsCentre(C1),
	h3 d.IsCentre(C2),
	h4 c.OnLine(L),
	h5 d.OnLine(L),
	h6 !b.OnLine(L),
) exists(a Point) a.OnCircle(C1) && a.OnCircle(C2) && a.OpposingSides(b, L)

// Diagrammatic inferences.

// center_inside_circle
@forward
axiom CenterInsideCircle(a Point, C Circle, h a.IsCentre(C)) a.InsideCircle(C)

// intersection_circle_circle_2: if a is on C1, b is in C1, a is in C2,
// and b is on C2, then C1 and C2 intersect.
@forward
axiom IntersectionCircleCircle2(
	a, b Point,
	C1, C2 Circle,
	h1 a.OnCircle(C1),
	h2 b.InsideCircle(C1),
	h3 a.InsideCircle(C2),
	h4 b.OnCircle(C2),
) C1.IntersectsCircle(C2)

// between_points: of three distinct points on a line, one is between the
// other two.
@forward
axiom BetweenPoints(
	a, b, c Point,
	L Line,
	h1 a != b,
	h2 b != c,
	h3 c != a,
	h4 a.OnLine(L),
	h5 b.OnLine(L),
	h6 c.OnLine(L),
) Between(a, b, c) || Between(b, a, c) || Between(a, c, b)

// Metric inferences.

// zero_segment_if
axiom ZeroSegmentIf(a, b Point, h Len(a, b) == 0) a == b

// zero_segment_onlyif
@forward
axiom ZeroSegmentOnlyif(a, b Point, h a == b) Len(a, b) == 0

// segment_gte_zero
axiom SegmentGteZero(a, b Point) 0 <= Len(a, b)

// segment_symmetric
@forward
axiom SegmentSymmetric(a, b Point) Len(a, b) == Len(b, a)

// Transfer inferences.

// between_if
@forward
axiom BetweenIf(a, b, c Point, h Between(a, b, c)) Len(a, b) + Len(b, c) == Len(a, c)

// point_on_circle_onlyif
@forward
axiom PointOnCircleOnlyif(
	a, b, c Point,
	C Circle,
	h1 a.IsCentre(C),
	h2 b.OnCircle(C),
	h3 c.OnCircle(C),
) Len(a, c) == Len(a, b)

// The length of distinct points is positive: from zero_segment_if and
// segment_gte_zero.
@forward
theorem LenPos(a, b Point, h a != b) 0 < Len(a, b) {
	var ne 0 != Len(a, b) = func(e 0 == Len(a, b)) { h(ZeroSegmentIf(a, b, e.Symm())) }
	exact LtOfLeNe(0, Len(a, b), SegmentGteZero(a, b), ne)
}
