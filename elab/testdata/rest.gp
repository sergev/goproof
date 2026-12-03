package p

// The rest of the arguments, f(a, ...) (§5.4), and of a destructuring,
// a, ... := v (§7.3).

axiom Pt() Type

axiom Q(x Pt) Prop

axiom R(x Pt) Prop

axiom Mk(a, b Pt, h a != b) exists(c Pt) Q(c) && R(c)

axiom Use(c Pt, hq Q(c), hr R(c)) Q(c) && R(c)

func Apart(a, b Pt) Prop { Q(a) && a != b }

// A hole proved by a part of an unfolded hypothesis, in reverse.
theorem Holes(a, b Pt, h Apart(a, b)) exists(c Pt) Q(c) && R(c) { exact Mk(b, a, ...) }

// The rest of a destructuring is named h1, h2, …, and fills holes.
theorem Rest(a, b Pt, h a != b) exists(c Pt) Q(c) && R(c) {
	c, ... := Mk(a, b, ...)
	exists c
	exact Use(c, h1, h2)
}

theorem RestHoles(a, b Pt, h a != b) exists(c Pt) Q(c) && R(c) {
	c, ... := Mk(a, b, ...)
	exists c
	exact Use(c, ...)
}

// Names first, then the rest; _ drops a part.
theorem Named(a, b Pt, h a != b) exists(c Pt) Q(c) {
	c, hq, ... := Mk(a, b, ...)
	exact Exists.Intro(c, hq)
}

theorem All(a, b Pt, h a != b) exists(c Pt) R(c) {
	_, ... := Mk(a, b, ...)
	exact Exists.Intro(_, h2)
}

// Nothing to take apart: the value is named.
theorem Whole(a Pt, hq Q(a), hr R(a)) Q(a) {
	u, ... := Use(a, ...)
	exact u
}

// A hole that is not a proof is inferred.
axiom Pick(a Pt, b Pt, h Q(b)) R(a)

theorem Inferred(a, b Pt, h Q(b)) R(a) { exact Pick(a, ...) }
