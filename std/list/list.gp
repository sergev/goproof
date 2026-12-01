// Package list defines functions on lists, and proves facts about them.
package list

var (
	[u, v, w Level]
	[A Type(u)]
	[B Type(v)]
	[C Type(w)]
)

// The number of elements.
func (xs List[A]) Length() Nat {
	switch xs {
	case Nil:        0
	case Cons(_, r): r.Length() + 1
	}
}

// xs followed by ys.
func (xs List[A]) Append(ys List[A]) List[A] {
	switch xs {
	case Nil:        ys
	case Cons(x, r): Cons(x, r.Append(ys))
	}
}

// f applied to each element.
func (xs List[A]) Map(f func(x A) B) List[B] {
	switch xs {
	case Nil:        Nil
	case Cons(x, r): Cons(f(x), r.Map(f))
	}
}

// Folds from the right and from the left.
func (xs List[A]) Foldr(f func(x A, acc B) B, z B) B {
	switch xs {
	case Nil:        z
	case Cons(x, r): f(x, r.Foldr(f, z))
	}
}

func (xs List[A]) Foldl(f func(acc B, x A) B, z B) B {
	switch xs {
	case Nil:        z
	case Cons(x, r): r.Foldl(f, f(z, x))
	}
}

// The elements in reverse order.
func (xs List[A]) Reverse() List[A] {
	switch xs {
	case Nil:        Nil
	case Cons(x, r): r.Reverse().Append(Cons(x, Nil))
	}
}

// The elements that satisfy p.
func (xs List[A]) Filter(p func(x A) Bool) List[A] {
	switch xs {
	case Nil: Nil
	case Cons(x, r):
		switch p(x) {
		case true:  Cons(x, r.Filter(p))
		case false: r.Filter(p)
		}
	}
}

// The element at position i, which the proof h shows exists.
func (xs List[A]) Get(i Nat, h i < xs.Length()) A {
	switch xs, i {
	case Nil, _:              Bool.NoConfusion(h)
	case Cons(x, _), Zero:    x
	case Cons(_, r), Succ(j): r.Get(j, h)
	}
}

// Membership: Mem[A, a](xs) when a is an element of xs.
type Mem[a A] inductive(xs List[A]) Prop {
	Head(r List[A])                      : Mem[A, a](Cons(a, r))
	Tail(b A, r List[A], h Mem[A, a](r)) : Mem[A, a](Cons(b, r))
}
