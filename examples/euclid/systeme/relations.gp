package systeme

// The diagrammatic relations, as methods on the sorts: c.OnLine(L) is
// Lean's c.onLine L.

axiom (p Point) OnLine(L Line) Prop

axiom (p Point) SameSide(q Point, L Line) Prop

axiom (p Point) OnCircle(C Circle) Prop

axiom (p Point) InsideCircle(C Circle) Prop

axiom (p Point) IsCentre(C Circle) Prop

axiom (C Circle) IntersectsCircle(D Circle) Prop

// Between(a, b, c): b is between a and c.
axiom Between(a, b, c Point) Prop

// The abbreviations.

func DistinctPointsOnLine(p, q Point, L Line) Prop {
	p.OnLine(L) && q.OnLine(L) && p != q
}

func (p Point) OpposingSides(q Point, L Line) Prop {
	!p.OnLine(L) && !q.OnLine(L) && !p.SameSide(q, L)
}
