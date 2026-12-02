package exercises

import "std/list"

// Insertion sort returns a sorted permutation of its input.
func insert(x Nat, l List[Nat]) List[Nat] {
	switch l {
	case Nil:        {x}
	case Cons(y, r): if x <= y { Cons(x, Cons(y, r)) } else { Cons(y, insert(x, r)) }
	}
}

func isort(l List[Nat]) List[Nat] {
	switch l {
	case Nil:        Nil
	case Cons(x, r): insert(x, isort(r))
	}
}

func le(a, b Nat) Prop { a <= b }

theorem InsertPerm(x Nat, l List[Nat]) list.Perm(insert(x, l), List.Cons(x, l)) {
	induction l {
	case Nil: exact list.PermRefl({x})
	case Cons(y, r, ih):
		if h := x <= y {
			simp insert, h
			exact list.PermRefl(_)
		} else {
			simp insert, h
			exact list.Perm.Trans(list.Perm.Cons(y, ih), list.Perm.Swap(x, y, r))
		}
	}
}

theorem IsortPerm(l List[Nat]) list.Perm(isort(l), l) {
	induction l {
	case Nil:            exact list.Perm.Nil
	case Cons(x, r, ih): exact list.Perm.Trans(InsertPerm(x, isort(r)), list.Perm.Cons(x, ih))
	}
}

theorem InsertSorted(x Nat, l List[Nat]) list.Sorted(le, l) -> list.Sorted(le, insert(x, l)) {
	induction l {
	case Nil:
		intro _
		exact list.SortedSingle(le, x)
	case Cons(y, r, ih):
		intro h
		if hxy := x <= y {
			simp insert, hxy
			apply list.SortedConsOf(x, _, _, h)
			intro z, m
			cases m {
			case Inl(e): rewrite e; exact hxy
			case Inr(m1):
				var yz y <= z = h.left(z, m1)
				show x <= z
				omega
			}
		} else {
			simp insert, hxy
			apply list.SortedConsOf(y, _, _, ih(h.right))
			intro z, m
			cases InsertPerm(x, r).MemOf(z, m) {
			case Inl(e):
				rewrite e
				show y <= x
				omega
			case Inr(m1): exact h.left(z, m1)
			}
		}
	}
}

theorem IsortSorted(l List[Nat]) list.Sorted(le, isort(l)) {
	induction l {
	case Nil:            exact list.SortedNil(le)
	case Cons(x, r, ih): exact InsertSorted(x, isort(r))(ih)
	}
}

theorem IsortCorrect(l List[Nat]) list.Sorted(le, isort(l)) && list.Perm(isort(l), l) {
	exact And.Mk(IsortSorted(l), IsortPerm(l))
}

#eval isort({3, 1, 2}) // {1, 2, 3}
