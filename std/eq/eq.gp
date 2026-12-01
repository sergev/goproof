// Package eq proves facts about equality, beyond the prelude's.
package eq

var (
	[u, v Level]
	[A Sort(u)]
	[B Sort(v)]
	[a, b, c A]
)

// Substitution: a property of a holds of b.
theorem Subst[p func(x A) Prop](h a == b, ha p(a)) p(b) {
	exact switch h {
	case Refl: ha
	}
}
