package exercises

import "std/list"

// Reversal reverses appending, and keeps the length and the elements.
theorem ReverseAppend(xs, ys List[Nat]) xs.Append(ys).Reverse() == ys.Reverse().Append(xs.Reverse()) { simp }

theorem ReverseLength(xs List[Nat]) xs.Reverse().Length() == xs.Length() { simp }

theorem MemReverse(a Nat, xs List[Nat]) list.Mem(a, xs.Reverse()) <-> list.Mem(a, xs) { simp }

theorem ReversePerm(xs List[Nat]) list.Perm(xs.Reverse(), xs) { exact xs.PermReverse() }

// Map and filter.
theorem MapLength(xs List[Nat]) xs.Map(func(n Nat) { 2 * n }).Length() == xs.Length() { simp }

theorem FilterShorter(xs List[Nat]) xs.Filter(func(n Nat) { decide(n > 3) }).Length() <= xs.Length() {
	exact xs.LengthFilterLe(_)
}

theorem MemFilterBig(a Nat, xs List[Nat], h list.Mem(a, xs.Filter(func(n Nat) { decide(n > 3) }))) a > 3 {
	simp at h
	exact h.right
}

// Membership in an append, and decided.
theorem MemAppendLeft(a Nat, xs, ys List[Nat], h list.Mem(a, xs)) list.Mem(a, xs.Append(ys)) {
	simp
	left
	exact h
}

theorem MemDecided() list.Mem(3, {1, 2, 3}) && !list.Mem(4, {1, 2, 3}) { decide }

// Take and drop split a list.
theorem TakeDrop(xs List[Nat], n Nat) xs.Take(n).Append(xs.Drop(n)) == xs { simp }

theorem DropLength(xs List[Nat]) xs.Drop(2).Length() == xs.Length() - 2 { simp }

// The sum of a list, by a fold, is additive.
func listSum(xs List[Nat]) Nat { xs.Foldr(func(x, acc Nat) { x + acc }, 0) }

theorem SumAppend(xs, ys List[Nat]) listSum(xs.Append(ys)) == listSum(xs) + listSum(ys) {
	induction xs {
	case Nil: simp listSum
	case Cons(x, r, ih):
		simp listSum at *
		omega
	}
}

// Every element is at most the maximum.
func maximum(xs List[Nat]) Nat { xs.Foldr(func(x, acc Nat) { x.Max(acc) }, 0) }

theorem LeMaximum(a Nat, xs List[Nat], h list.Mem(a, xs)) a <= maximum(xs) {
	induction xs {
	case Nil: exfalso; exact h
	case Cons(x, r, ih):
		simp maximum at *
		cases h {
		case Inl(e): rewrite e; exact x.LeMaxLeft(_)
		case Inr(m): exact Nat.LeTrans(_, _, _, ih(m), x.LeMaxRight(_))
		}
	}
}
