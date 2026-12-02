package list

var (
	[u, v, w Level]
	[A Type(u)]
	[B Type(v)]
	[C Type(w)]
)

// Append.
@simp
theorem (xs List[A]) NilAppend() List.Nil.Append(xs) == xs { rfl }

@simp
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
@simp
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
		rewrite ih, r.Length().SuccAdd(ys.Length())
	}
}

@simp
theorem (xs List[A]) LengthMap(f func(x A) B) xs.Map(f).Length() == xs.Length() {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Map, List.Length
		rewrite ih
	}
}

@simp
theorem (xs List[A]) LengthReverse() xs.Reverse().Length() == xs.Length() {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Reverse
		rewrite r.Reverse().LengthAppend({x}), ih
	}
}

// Map.
@simp
theorem (xs List[A]) MapAppend(ys List[A], f func(x A) B) xs.Append(ys).Map(f) == xs.Map(f).Append(ys.Map(f)) {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Append, List.Map
		rewrite ih
	}
}

@simp
theorem (xs List[A]) MapMap(f func(x A) B, g func(y B) C) xs.Map(f).Map(g) == xs.Map(func(x A) { g(f(x)) }) {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Map
		rewrite ih
	}
}

// Reverse.
@simp
theorem (xs List[A]) ReverseAppend(ys List[A]) xs.Append(ys).Reverse() == ys.Reverse().Append(xs.Reverse()) {
	induction xs {
	case Nil:
		show ys.Reverse() == ys.Reverse().Append(List.Nil)
		rewrite ys.Reverse().AppendNil()
	case Cons(x, r, ih):
		unfold List.Append, List.Reverse
		rewrite ih, ys.Reverse().AppendAssoc(r.Reverse(), {x})
	}
}

@simp
theorem (xs List[A]) ReverseReverse() xs.Reverse().Reverse() == xs {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Reverse
		rewrite r.Reverse().ReverseAppend({x}), ih
	}
}

// Foldr.
@simp
theorem (xs List[A]) FoldrAppend(ys List[A], f func(x A, acc B) B, z B) xs.Append(ys).Foldr(f, z) == xs.Foldr(f, ys.Foldr(f, z)) {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Append, List.Foldr
		rewrite ih
	}
}

@simp
theorem (xs List[A]) MapId() xs.Map(func(x A) { x }) == xs {
	induction xs {
	case Nil:            rfl
	case Cons(x, r, ih): simp ih
	}
}

@simp
theorem (xs List[A]) MapReverse(f func(x A) B) xs.Reverse().Map(f) == xs.Map(f).Reverse() {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		unfold List.Reverse
		simp ih
	}
}

@simp
theorem (xs List[A]) ReverseCons(x A) List.Cons(x, xs).Reverse() == xs.Reverse().Append({x}) { rfl }

// Foldl.
@simp
theorem (xs List[A]) FoldlAppend(ys List[A], f func(acc B, x A) B, z B) xs.Append(ys).Foldl(f, z) == ys.Foldl(f, xs.Foldl(f, z)) {
	induction xs generalizing z {
	case Nil:            rfl
	case Cons(x, r, ih): exact ih(f(z, x))
	}
}

theorem (xs List[A]) FoldlReverse(f func(acc B, x A) B, z B) xs.Reverse().Foldl(f, z) == xs.Foldr(func(x A, acc B) { f(acc, x) }, z) {
	induction xs {
	case Nil:            rfl
	case Cons(x, r, ih): simp ih
	}
}

// Filter.
theorem (xs List[A]) LengthFilterLe(p func(x A) Bool) xs.Filter(p).Length() <= xs.Length() {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		cases boolCases(p(x)) {
		case Inl(h):
			rewrite r.FilterConsFalse(x, p, h)
			simp
			omega
		case Inr(h):
			rewrite r.FilterConsTrue(x, p, h)
			simp
			omega
		}
	}
}

@simp
theorem (xs List[A]) FilterAppend(ys List[A], p func(x A) Bool) xs.Append(ys).Filter(p) == xs.Filter(p).Append(ys.Filter(p)) {
	induction xs {
	case Nil: rfl
	case Cons(x, r, ih):
		cases boolCases(p(x)) {
		case Inl(h):
			simp
			rewrite r.Append(ys).FilterConsFalse(x, p, h), r.FilterConsFalse(x, p, h), ih
		case Inr(h):
			simp
			rewrite r.Append(ys).FilterConsTrue(x, p, h), r.FilterConsTrue(x, p, h), ih
		}
	}
}

theorem boolCases(b Bool) b == false || b == true {
	cases b {
	case false: left; rfl
	case true:  right; rfl
	}
}
