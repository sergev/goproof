package list

var (
	[u, v, w Level]
	[A Type(u)]
	[B Type(v)]
	[C Type(w)]
)

// The equations of each function on Nil and Cons, for simp.
@simp
theorem LengthNil() List.Nil[A: A].Length() == 0 { rfl }

@simp
theorem (r List[A]) LengthCons(x A) List.Cons(x, r).Length() == r.Length() + 1 { rfl }

@simp
theorem (r List[A]) ConsAppend(x A, ys List[A]) List.Cons(x, r).Append(ys) == List.Cons(x, r.Append(ys)) { rfl }

@simp
theorem MapNil(f func(x A) B) List.Nil.Map(f) == List.Nil { rfl }

@simp
theorem (r List[A]) MapCons(x A, f func(x A) B) List.Cons(x, r).Map(f) == List.Cons(f(x), r.Map(f)) { rfl }

@simp
theorem FoldrNil(f func(x A, acc B) B, z B) List.Nil.Foldr(f, z) == z { rfl }

@simp
theorem (r List[A]) FoldrCons(x A, f func(x A, acc B) B, z B) List.Cons(x, r).Foldr(f, z) == f(x, r.Foldr(f, z)) { rfl }

@simp
theorem FoldlNil(f func(acc B, x A) B, z B) List.Nil.Foldl(f, z) == z { rfl }

@simp
theorem (r List[A]) FoldlCons(x A, f func(acc B, x A) B, z B) List.Cons(x, r).Foldl(f, z) == r.Foldl(f, f(z, x)) { rfl }

@simp
theorem ReverseNil() List.Nil[A: A].Reverse() == List.Nil { rfl }

@simp
theorem FilterNil(p func(x A) Bool) List.Nil.Filter(p) == List.Nil { rfl }

theorem (r List[A]) FilterConsTrue(x A, p func(x A) Bool, h p(x) == true) List.Cons(x, r).Filter(p) == List.Cons(x, r.Filter(p)) {
	show (switch p(x) {
	case true:  List.Cons(x, r.Filter(p))
	case false: r.Filter(p)
	}) == List.Cons(x, r.Filter(p))
	rewrite h
}

theorem (r List[A]) FilterConsFalse(x A, p func(x A) Bool, h p(x) == false) List.Cons(x, r).Filter(p) == r.Filter(p) {
	show (switch p(x) {
	case true:  List.Cons(x, r.Filter(p))
	case false: r.Filter(p)
	}) == r.Filter(p)
	rewrite h
}

@simp
theorem TakeNil(n Nat) List.Nil[A: A].Take(n) == List.Nil {
	cases n {
	case Zero:    rfl
	case Succ(k): rfl
	}
}

@simp
theorem (xs List[A]) TakeZero() xs.Take(0) == List.Nil {
	cases xs {
	case Nil:        rfl
	case Cons(x, r): rfl
	}
}

@simp
theorem (r List[A]) TakeConsSucc(x A, n Nat) List.Cons(x, r).Take(n + 1) == List.Cons(x, r.Take(n)) { rfl }

@simp
theorem DropNil(n Nat) List.Nil[A: A].Drop(n) == List.Nil {
	cases n {
	case Zero:    rfl
	case Succ(k): rfl
	}
}

@simp
theorem (xs List[A]) DropZero() xs.Drop(0) == xs {
	cases xs {
	case Nil:        rfl
	case Cons(x, r): rfl
	}
}

@simp
theorem (r List[A]) DropConsSucc(x A, n Nat) List.Cons(x, r).Drop(n + 1) == r.Drop(n) { rfl }

@simp
theorem ZipNil(ys List[B]) List.Nil[A: A].Zip(ys) == List.Nil { rfl }

@simp
theorem (xs List[A]) ZipNilRight() xs.Zip(List.Nil[A: B]) == List.Nil {
	cases xs {
	case Nil:        rfl
	case Cons(x, r): rfl
	}
}

@simp
theorem (r List[A]) ZipConsCons(x A, y B, s List[B]) List.Cons(x, r).Zip(List.Cons(y, s)) == List.Cons(Prod.Mk(x, y), r.Zip(s)) { rfl }

@simp
theorem AllNil(p func(x A) Bool) List.Nil.All(p) == true { rfl }

@simp
theorem (r List[A]) AllCons(x A, p func(x A) Bool) List.Cons(x, r).All(p) == and(p(x), r.All(p)) { rfl }

@simp
theorem AnyNil(p func(x A) Bool) List.Nil.Any(p) == false { rfl }

@simp
theorem (r List[A]) AnyCons(x A, p func(x A) Bool) List.Cons(x, r).Any(p) == or(p(x), r.Any(p)) { rfl }
