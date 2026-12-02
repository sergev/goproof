package list

var (
	[u Level]
	[A Type(u)]
)

// Sorted lists.
theorem SortedNil(r func(a, b A) Prop) Sorted(r, List.Nil) { exact True.Intro }

@simp
theorem SortedCons(r func(a, b A) Prop, x A, t List[A]) Sorted(r, List.Cons(x, t)) <-> (forall(y A) Mem(y, t) -> r(x, y)) && Sorted(r, t) {
	exact IffRefl(_)
}

theorem SortedSingle(r func(a, b A) Prop, x A) Sorted(r, {x}) {
	constructor
	intro y, m; exfalso; exact m
	exact True.Intro
}

theorem SortedTail[r func(a, b A) Prop, x A, t List[A]](h Sorted(r, List.Cons(x, t))) Sorted(r, t) { exact h.right }

theorem SortedHead[r func(a, b A) Prop, x A, t List[A]](h Sorted(r, List.Cons(x, t)), y A, m Mem(y, t)) r(x, y) { exact h.left(y, m) }

// A sorted list stays sorted under a weaker relation, and when an
// element is put in front that is related to all of it.
theorem SortedImp[r, s func(a, b A) Prop](f forall(a, b A) r(a, b) -> s(a, b), l List[A], h Sorted(r, l)) Sorted(s, l) {
	induction l {
	case Nil: exact True.Intro
	case Cons(x, t, ih):
		constructor
		intro y, m; exact f(x, y, h.left(y, m))
		exact ih(h.right)
	}
}

theorem SortedConsOf[r func(a, b A) Prop](x A, t List[A], h1 forall(y A) Mem(y, t) -> r(x, y), h2 Sorted(r, t)) Sorted(r, List.Cons(x, t)) {
	exact And.Mk(h1, h2)
}
