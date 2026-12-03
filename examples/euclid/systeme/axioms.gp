package systeme

// The inference rules used. Lean's conjunctions of hypotheses are
// separate parameters.

// Constructions.

// circle_from_points
axiom CircleFromPoints(a, b Point, h a != b) exists(C Circle) IsCentre(a, C) && OnCircle(b, C)

// intersection_circles
axiom IntersectionCircles(C1, C2 Circle, h IntersectsCircle(C1, C2)) exists(a Point) OnCircle(a, C1) && OnCircle(a, C2)

// intersection_opposite_side
axiom IntersectionOppositeSide(C1, C2 Circle, b, c, d Point, L Line, h1 IntersectsCircle(C1, C2), h2 IsCentre(c, C1), h3 IsCentre(d, C2), h4 OnLine(c, L), h5 OnLine(d, L), h6 !OnLine(b, L)) exists(a Point) OnCircle(a, C1) && OnCircle(a, C2) && OpposingSides(a, b, L)

// Diagrammatic inferences.

// center_inside_circle
axiom CenterInsideCircle(a Point, C Circle, h IsCentre(a, C)) InsideCircle(a, C)

// intersection_circle_circle_2: if a is on C1, b is in C1, a is in C2,
// and b is on C2, then C1 and C2 intersect.
axiom IntersectionCircleCircle2(a, b Point, C1, C2 Circle, h1 OnCircle(a, C1), h2 InsideCircle(b, C1), h3 InsideCircle(a, C2), h4 OnCircle(b, C2)) IntersectsCircle(C1, C2)

// between_points: of three distinct points on a line, one is between the
// other two.
axiom BetweenPoints(a, b, c Point, L Line, h1 a != b, h2 b != c, h3 c != a, h4 OnLine(a, L), h5 OnLine(b, L), h6 OnLine(c, L)) Between(a, b, c) || Between(b, a, c) || Between(a, c, b)

// Metric inferences.

// zero_segment_if
axiom ZeroSegmentIf(a, b Point, h Len(a, b) == 0) a == b

// zero_segment_onlyif
axiom ZeroSegmentOnlyif(a, b Point, h a == b) Len(a, b) == 0

// segment_gte_zero
axiom SegmentGteZero(a, b Point) 0 <= Len(a, b)

// segment_symmetric
axiom SegmentSymmetric(a, b Point) Len(a, b) == Len(b, a)

// Transfer inferences.

// between_if
axiom BetweenIf(a, b, c Point, h Between(a, b, c)) Len(a, b) + Len(b, c) == Len(a, c)

// point_on_circle_onlyif
axiom PointOnCircleOnlyif(a, b, c Point, C Circle, h1 IsCentre(a, C), h2 OnCircle(b, C), h3 OnCircle(c, C)) Len(a, c) == Len(a, b)
