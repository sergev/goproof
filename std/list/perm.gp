package list

var (
	[u Level]
	[A Type(u)]
	[l1, l2, l3 List[A]]
)

// Permutation is an equivalence.
theorem PermRefl(l List[A]) Perm(l, l) {
	induction l {
	case Nil:            exact Perm.Nil
	case Cons(x, r, ih): exact Perm.Cons(x, ih)
	}
}

theorem (h Perm(l1, l2)) Symm() Perm(l2, l1) {
	induction h {
	case Nil:                 exact Perm.Nil
	case Cons(x, _, ih):      exact Perm.Cons(x, ih)
	case Swap(x, y, l):       exact Perm.Swap(y, x, l)
	case Trans(_, _, i1, i2): exact Perm.Trans(i2, i1)
	}
}

// Permutations keep the length and the elements.
theorem (h Perm(l1, l2)) LengthEq() l1.Length() == l2.Length() {
	induction h {
	case Nil:                 rfl
	case Cons(x, _, ih):      simp ih
	case Swap(x, y, l):       rfl
	case Trans(_, _, i1, i2): rewrite i1, i2
	}
}

theorem (h Perm(l1, l2)) MemOf(a A, m Mem(a, l1)) Mem(a, l2) {
	revert m
	induction h {
	case Nil: intro m; exact m
	case Cons(x, _, ih):
		intro m
		cases m {
		case Inl(e): left; exact e
		case Inr(n): right; exact ih(n)
		}
	case Swap(x, y, l):
		intro m
		cases m {
		case Inl(e): right; left; exact e
		case Inr(n):
			cases n {
			case Inl(e): left; exact e
			case Inr(k): right; right; exact k
			}
		}
	case Trans(_, _, i1, i2):
		intro m
		exact i2(i1(m))
	}
}

theorem (h Perm(l1, l2)) MemIff(a A) Mem(a, l1) <-> Mem(a, l2) {
	constructor
	intro m; exact h.MemOf(a, m)
	intro m; exact h.Symm().MemOf(a, m)
}

// Appending keeps permutations.
theorem (h Perm(l1, l2)) AppendRight(l List[A]) Perm(l1.Append(l), l2.Append(l)) {
	induction h {
	case Nil:                 exact PermRefl(l)
	case Cons(x, _, ih):      exact Perm.Cons(x, ih)
	case Swap(x, y, r):       exact Perm.Swap(x, y, r.Append(l))
	case Trans(_, _, i1, i2): exact Perm.Trans(i1, i2)
	}
}

theorem (l List[A]) PermAppendLeft(h Perm(l1, l2)) Perm(l.Append(l1), l.Append(l2)) {
	induction l {
	case Nil:            exact h
	case Cons(x, r, ih): exact Perm.Cons(x, ih)
	}
}

// An element appended moves to the front.
theorem (l List[A]) PermAppendSingle(x A) Perm(l.Append({x}), List.Cons(x, l)) {
	induction l {
	case Nil:            exact PermRefl({x})
	case Cons(y, r, ih): exact Perm.Trans(Perm.Cons(y, ih), Perm.Swap(x, y, r))
	}
}

theorem (l List[A]) PermReverse() Perm(l.Reverse(), l) {
	induction l {
	case Nil: exact Perm.Nil
	case Cons(x, r, ih):
		show Perm(r.Reverse().Append({x}), List.Cons(x, r))
		exact Perm.Trans(r.Reverse().PermAppendSingle(x), Perm.Cons(x, ih))
	}
}
