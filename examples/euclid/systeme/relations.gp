package systeme

// The diagrammatic relations. Lean's c.onLine L is OnLine(c, L): an
// axiomatized sort is not a type that methods can be declared on.

axiom OnLine(p Point, L Line) Prop

axiom SameSide(p, q Point, L Line) Prop

axiom OnCircle(p Point, C Circle) Prop

axiom InsideCircle(p Point, C Circle) Prop

axiom IsCentre(p Point, C Circle) Prop

axiom IntersectsCircle(C1, C2 Circle) Prop

// Between(a, b, c): b is between a and c.
axiom Between(a, b, c Point) Prop

// The abbreviations.

func DistinctPointsOnLine(p, q Point, L Line) Prop {
	OnLine(p, L) && OnLine(q, L) && p != q
}

func OpposingSides(p, q Point, L Line) Prop {
	!OnLine(p, L) && !OnLine(q, L) && !SameSide(p, q, L)
}
