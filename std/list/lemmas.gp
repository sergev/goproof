package list

var (
	[u, v, w Level]
	[A Type(u)]
	[B Type(v)]
	[C Type(w)]
)

// Facts about Nat that std/nat proves too, until imports (M9).
theorem succAdd(n, m Nat) n + 1 + m == n + m + 1 {
	induction m {
	case Zero: rfl
	case Succ(k, ih):
		show n + 1 + k + 1 == n + k + 1 + 1
		rewrite ih
	}
}

// Append.
theorem (xs List[A]) NilAppend() List.Nil.Append(xs) == xs { rfl }

theorem (xs List[A]) AppendNil() xs.Append(List.Nil) == xs {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Append
		rewrite ih
	}
}

theorem (xs List[A]) AppendAssoc(ys, zs List[A]) xs.Append(ys).Append(zs) == xs.Append(ys.Append(zs)) {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Append
		rewrite ih
	}
}

// Length.
theorem (xs List[A]) LengthAppend(ys List[A]) xs.Append(ys).Length() == xs.Length() + ys.Length() {
	induction xs {
	case Nil:
		show ys.Length() == 0 + ys.Length()
		induction ys {
		case Nil: rfl
		case Cons(y, r, ih):
			unfold List.Length
			show r.Length() + 1 == 0 + r.Length() + 1
			rewrite <-ih
		}
	case Cons(x, r, ih):
		unfold List.Append, List.Length
		rewrite ih, succAdd(r.Length(), ys.Length())
	}
}

theorem (xs List[A]) LengthMap(f func(x A) B) xs.Map(f).Length() == xs.Length() {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Map, List.Length
		rewrite ih
	}
}

theorem (xs List[A]) LengthReverse() xs.Reverse().Length() == xs.Length() {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Reverse
		rewrite r.Reverse().LengthAppend(List.Cons(x, List.Nil)), ih
	}
}

// Map.
theorem (xs List[A]) MapAppend(ys List[A], f func(x A) B) xs.Append(ys).Map(f) == xs.Map(f).Append(ys.Map(f)) {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Append, List.Map
		rewrite ih
	}
}

theorem (xs List[A]) MapMap(f func(x A) B, g func(y B) C) xs.Map(f).Map(g) == xs.Map(func(x A) { g(f(x)) }) {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Map
		rewrite ih
	}
}

// Reverse.
theorem (xs List[A]) ReverseAppend(ys List[A]) xs.Append(ys).Reverse() == ys.Reverse().Append(xs.Reverse()) {
	induction xs {
	case Nil:
		show ys.Reverse() == ys.Reverse().Append(List.Nil)
		rewrite ys.Reverse().AppendNil()
	case Cons(x, r, ih):
		unfold List.Append, List.Reverse
		rewrite ih, ys.Reverse().AppendAssoc(r.Reverse(), List.Cons(x, List.Nil))
	}
}

theorem (xs List[A]) ReverseReverse() xs.Reverse().Reverse() == xs {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Reverse
		rewrite r.Reverse().ReverseAppend(List.Cons(x, List.Nil)), ih
	}
}

// Foldr.
theorem (xs List[A]) FoldrAppend(ys List[A], f func(x A, acc B) B, z B) xs.Append(ys).Foldr(f, z) == xs.Foldr(f, ys.Foldr(f, z)) {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Append, List.Foldr
		rewrite ih
	}
}

// Membership.
var [a A]

theorem (xs List[A]) MemAppendLeft(ys List[A], h Mem[A, a](xs)) Mem[A, a](xs.Append(ys)) {
	induction h {
	case Head(r):            exact Mem.Head(r.Append(ys))
	case Tail(b, r, h', ih): exact Mem.Tail(b, r.Append(ys), ih)
	}
}

theorem (xs List[A]) MemAppendRight(ys List[A], h Mem[A, a](ys)) Mem[A, a](xs.Append(ys)) {
	induction xs {
	case Nil:            exact h
	case Cons(x, r, ih): exact Mem.Tail(x, r.Append(ys), ih)
	}
}

theorem (xs List[A]) MemOfMemAppend(ys List[A], h Mem[A, a](xs.Append(ys))) Mem[A, a](xs) || Mem[A, a](ys) {
	induction xs {
	case Nil: right; exact h
	case Cons(x, r, ih):
		cases h {
		case Head(_): left; exact Mem.Head(r)
		case Tail(_, _, h'):
			cases ih(h') {
			case Inl(m): left; exact Mem.Tail(x, r, m)
			case Inr(m): right; exact m
			}
		}
	}
}

theorem (xs List[A]) MemMap(f func(x A) B, h Mem[A, a](xs)) Mem[B, f(a)](xs.Map(f)) {
	induction h {
	case Head(r):            exact Mem.Head(r.Map(f))
	case Tail(b, r, h', ih): exact Mem.Tail(f(b), r.Map(f), ih)
	}
}
