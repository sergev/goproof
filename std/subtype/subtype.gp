// Package subtype defines the values of a type that satisfy a predicate,
// and proves facts about them.
package subtype

var (
	[u Level]
	[A Type(u)]
	[p func(a A) Prop]
)

// A value with a proof that it satisfies p.
type Subtype struct {
	Val      A
	Property p(Val)
}

// Two values of a subtype are equal when their values are: the proofs
// are equal by proof irrelevance.
theorem (x Subtype[A, p]) Ext(y Subtype[A, p], h x.Val == y.Val) x == y {
	cases x {
	case Mk(a, ha):
		cases y {
		case Mk(b, hb):
			var e a == b = h
			subst e
			rfl
		}
	}
}

theorem (x Subtype[A, p]) ExtIff(y Subtype[A, p]) x == y <-> x.Val == y.Val {
	constructor
	intro h; rewrite h
	intro h; exact x.Ext(y, h)
}

@simp
theorem ValMk(a A, h p(a)) Subtype.Mk[p: p](a, h).Val == a { rfl }

@simp
theorem (x Subtype[A, p]) MkVal() Subtype.Mk[p: p](x.Val, x.Property) == x { rfl }
