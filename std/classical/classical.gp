// Package classical declares the axiom of choice, and what follows from
// it alone (spec §8.7). Excluded middle needs Propext of std/logic too,
// and waits for imports (M9).
package classical

// A nonempty type has an element.
axiom Choice[u Level, A Sort(u)](h Nonempty[A]) A

var (
	[u Level]
	[A Sort(u)]
	[p func(x A) Prop]
)

// A witness with its property, chosen.
func IndefiniteDescription(h exists(x A) p(x)) PSigma[A, p] {
	Choice(
		switch h {
		case Intro(w, hw): Nonempty.Intro(PSigma.Mk(w, hw))
		},
	)
}

// An element with the property, chosen.
func Choose(h exists(x A) p(x)) A { IndefiniteDescription(h).fst }

// The element chosen has the property.
theorem ChooseSpec(h exists(x A) p(x)) p(Choose(h)) {
	exact IndefiniteDescription(h).snd
}

// A function from a total relation, chosen.
theorem Skolem[v Level, B Sort(v), r func(x A, y B) Prop](h forall(x A) exists(y B) r(x, y)) exists(f func(x A) B) forall(x A) r(x, f(x)) {
	exact Exists.Intro(func(x A) { Choose(h(x)) }, func(x A) { ChooseSpec(h(x)) })
}
