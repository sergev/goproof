// Package list defines functions on lists, and proves facts about them.
package list

import "std/fin"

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
	case Cons(x, r): r.Reverse().Append({x})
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

// The element at a position of type Fin[xs.Length()].
func (xs List[A]) At(i fin.Fin[xs.Length()]) A { xs.Get(i.Val, i.IsLt) }

// The first n elements, and the rest.
func (xs List[A]) Take(n Nat) List[A] {
	switch xs, n {
	case Nil, _:              Nil
	case Cons(_, _), Zero:    Nil
	case Cons(x, r), Succ(k): Cons(x, r.Take(k))
	}
}

func (xs List[A]) Drop(n Nat) List[A] {
	switch xs, n {
	case Nil, _:              Nil
	case Cons(x, r), Zero:    Cons(x, r)
	case Cons(_, r), Succ(k): r.Drop(k)
	}
}

// The pairs of elements at the same positions, as long as the shorter
// list.
func (xs List[A]) Zip(ys List[B]) List[Prod[A, B]] {
	switch xs, ys {
	case Nil, _:                 Nil
	case Cons(_, _), Nil:        Nil
	case Cons(x, r), Cons(y, s): Cons(Prod.Mk(x, y), r.Zip(s))
	}
}

// Whether p holds for all elements, and for some.
func (xs List[A]) All(p func(x A) Bool) Bool {
	switch xs {
	case Nil:        true
	case Cons(x, r): and(p(x), r.All(p))
	}
}

func (xs List[A]) Any(p func(x A) Bool) Bool {
	switch xs {
	case Nil:        false
	case Cons(x, r): or(p(x), r.Any(p))
	}
}

// Membership: Mem(a, xs) when a is an element of xs.
func Mem(a A, xs List[A]) Prop {
	switch xs {
	case Nil:        False
	case Cons(x, r): a == x || Mem(a, r)
	}
}

// Sorted(r, xs) when r holds between each element and every later one.
func Sorted(r func(a, b A) Prop, xs List[A]) Prop {
	switch xs {
	case Nil:        True
	case Cons(x, t): (forall(y A) Mem(y, t) -> r(x, y)) && Sorted(r, t)
	}
}

// Permutations: Perm(xs, ys) when ys reorders xs.
type Perm inductive(xs, ys List[A]) Prop {
	Nil                                                         : Perm(List.Nil[A: A], List.Nil)
	Cons[l1, l2 List[A]](x A, h Perm(l1, l2))                   : Perm(Cons(x, l1), Cons(x, l2))
	Swap(x, y A, l List[A])                                     : Perm(Cons(y, Cons(x, l)), Cons(x, Cons(y, l)))
	Trans[l1, l2, l3 List[A]](h1 Perm(l1, l2), h2 Perm(l2, l3)) : Perm(l1, l3)
}
