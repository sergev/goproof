package list

import "std/fin"

var (
	[u, v Level]
	[A Type(u)]
	[B Type(v)]
)

// Get and At.
@simp
theorem (r List[A]) GetConsZero(x A, h 0 < List.Cons(x, r).Length()) List.Cons(x, r).Get(0, h) == x { rfl }

@simp
theorem (r List[A]) GetConsSucc(x A, i Nat, h i + 1 < List.Cons(x, r).Length()) List.Cons(x, r).Get(i+1, h) == r.Get(i, h) { rfl }

theorem (xs List[A]) GetMem(i Nat, h i < xs.Length()) Mem(xs.Get(i, h), xs) {
	induction xs generalizing i {
	case Nil: exfalso; simp at h
	case Cons(x, r, ih):
		cases i {
		case Zero:    left; rfl
		case Succ(j): right; exact ih(j, h)
		}
	}
}

theorem (xs List[A]) GetMap(f func(x A) B, i Nat, h i < xs.Map(f).Length()) xs.Map(f).Get(i, h) == f(xs.Get(i, proof { rewrite xs.LengthMap(f) at h; exact h })) {
	induction xs generalizing i {
	case Nil: exfalso; simp at h
	case Cons(x, r, ih):
		cases i {
		case Zero:    rfl
		case Succ(j): exact ih(j, h)
		}
	}
}

theorem (xs List[A]) GetAppendLeft(ys List[A], i Nat, h i < xs.Length()) xs.Append(ys).Get(i, proof { rewrite xs.LengthAppend(ys); omega }) == xs.Get(i, h) {
	induction xs generalizing i {
	case Nil: exfalso; simp at h
	case Cons(x, r, ih):
		cases i {
		case Zero:    rfl
		case Succ(j): exact ih(j, h)
		}
	}
}

theorem (xs List[A]) AtEq(i fin.Fin[xs.Length()]) xs.At(i) == xs.Get(i.Val, i.IsLt) { rfl }

theorem (xs List[A]) AtMem(i fin.Fin[xs.Length()]) Mem(xs.At(i), xs) { exact xs.GetMem(i.Val, i.IsLt) }

// Take and drop.
@simp
theorem (xs List[A]) TakeAppendDrop(n Nat) xs.Take(n).Append(xs.Drop(n)) == xs {
	induction xs generalizing n {
	case Nil: simp
	case Cons(x, r, ih):
		cases n {
		case Zero:    rfl
		case Succ(k): simp ih
		}
	}
}

theorem (n Nat) SuccMinSucc(m Nat) (n + 1).Min(m + 1) == n.Min(m) + 1 {
	unfold Nat.Min
	cases decision[q: n <= m] {
	case IsTrue(h):
		var h2 n + 1 <= m + 1 = proof { omega }
		simp h, h2
	case IsFalse(h):
		var h2 !(n + 1 <= m + 1) = proof { omega }
		simp h, h2
	}
}

func decision[q Prop, d Decidable[q]]() Decidable[q] { d }

theorem (xs List[A]) LengthTake(n Nat) xs.Take(n).Length() == n.Min(xs.Length()) {
	induction xs generalizing n {
	case Nil:
		rewrite TakeNil[A: A](n)
		unfold Nat.Min
		cases decision[q: n <= 0] {
		case IsTrue(h):  rewrite IfPos(_, n, 0, h); simp; omega
		case IsFalse(h): rewrite IfNeg(_, n, 0, h)
		}
	case Cons(x, r, ih):
		cases n {
		case Zero: rfl
		case Succ(k):
			simp
			rewrite ih(k), k.SuccMinSucc(r.Length())
		}
	}
}

@simp
theorem (xs List[A]) LengthDrop(n Nat) xs.Drop(n).Length() == xs.Length() - n {
	induction xs generalizing n {
	case Nil: simp
	case Cons(x, r, ih):
		cases n {
		case Zero:    rfl
		case Succ(k): simp ih; omega
		}
	}
}

// Zip.
theorem (xs List[A]) LengthZip(ys List[B]) xs.Zip(ys).Length() == xs.Length().Min(ys.Length()) {
	induction xs generalizing ys {
	case Nil:
		show 0 == (0).Min(ys.Length())
		unfold Nat.Min
		rewrite IfPos(_, 0, ys.Length(), ys.Length().ZeroLe())
	case Cons(x, r, ih):
		cases ys {
		case Nil:
			show 0 == (r.Length() + 1).Min(0)
			unfold Nat.Min
			var h2 !(r.Length() + 1 <= 0) = proof { omega }
			simp h2
		case Cons(y, s):
			simp
			rewrite ih(s), r.Length().SuccMinSucc(s.Length())
		}
	}
}
