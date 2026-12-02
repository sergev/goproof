package list

var (
	[u, v Level]
	[A Type(u)]
	[B Type(v)]
)

// Membership.
@simp
theorem MemNil(a A) !Mem(a, List.Nil) {
	intro h
	exact h
}

@simp
theorem MemCons(a, x A, r List[A]) Mem(a, List.Cons(x, r)) <-> a == x || Mem(a, r) { exact IffRefl(_) }

theorem MemConsSelf(a A, r List[A]) Mem(a, List.Cons(a, r)) {
	left
	rfl
}

theorem MemConsOf[a A](x A, r List[A], h Mem(a, r)) Mem(a, List.Cons(x, r)) {
	right
	exact h
}

@simp
theorem (xs List[A]) MemAppend(a A, ys List[A]) Mem(a, xs.Append(ys)) <-> Mem(a, xs) || Mem(a, ys) {
	induction xs {
	case Nil:
		constructor
		intro h; right; exact h
		intro h
		cases h {
		case Inl(n): exfalso; exact n
		case Inr(m): exact m
		}
	case Cons(x, r, ih):
		constructor
		intro h
		cases h {
		case Inl(e): left; left; exact e
		case Inr(m):
			cases ih.mp(m) {
			case Inl(m1): left; right; exact m1
			case Inr(m2): right; exact m2
			}
		}
		intro h
		cases h {
		case Inl(m):
			cases m {
			case Inl(e):  left; exact e
			case Inr(m1): right; exact ih.mpr(Or.Inl(m1))
			}
		case Inr(m2): right; exact ih.mpr(Or.Inr(m2))
		}
	}
}

theorem (xs List[A]) MemMapOf[a A](f func(x A) B, h Mem(a, xs)) Mem(f(a), xs.Map(f)) {
	induction xs {
	case Nil: exfalso; exact h
	case Cons(x, r, ih):
		cases h {
		case Inl(e): left; rewrite e
		case Inr(m): right; exact ih(m)
		}
	}
}

theorem (xs List[A]) MemMap(b B, f func(x A) B) Mem(b, xs.Map(f)) <-> exists(a A) Mem(a, xs) && f(a) == b {
	induction xs {
	case Nil:
		constructor
		intro h; exfalso; exact h
		intro {a, m, _}; exact m
	case Cons(x, r, ih):
		constructor
		intro h
		cases h {
		case Inl(e): exact Exists.Intro(x, And.Mk(MemConsSelf(x, r), e.Symm()))
		case Inr(m):
			a, ma, ea := ih.mp(m)
			exact Exists.Intro(a, And.Mk(MemConsOf(x, r, ma), ea))
		}
		intro {a, ma, ea}
		cases ma {
		case Inl(e):
			left
			rewrite <-ea, e
		case Inr(m):
			right
			exact ih.mpr(Exists.Intro(a, And.Mk(m, ea)))
		}
	}
}

@simp
theorem (xs List[A]) MemFilter(a A, p func(x A) Bool) Mem(a, xs.Filter(p)) <-> Mem(a, xs) && p(a) == true {
	induction xs {
	case Nil:
		constructor
		intro h; exfalso; exact h
		intro {m, _}; exact m
	case Cons(x, r, ih):
		cases boolCases(p(x)) {
		case Inl(hf):
			rewrite r.FilterConsFalse(x, p, hf)
			constructor
			intro h
			cases ih.mp(h) {
			case Mk(m, hp): exact And.Mk(MemConsOf(x, r, m), hp)
			}
			intro {m, hp}
			cases m {
			case Inl(e):
				exfalso
				rewrite e at hp
				rewrite hf at hp
				injection hp
			case Inr(m1): exact ih.mpr(And.Mk(m1, hp))
			}
		case Inr(ht):
			rewrite r.FilterConsTrue(x, p, ht)
			constructor
			intro h
			cases h {
			case Inl(e):
				constructor
				left; exact e
				rewrite e; exact ht
			case Inr(m):
				cases ih.mp(m) {
				case Mk(m1, hp): exact And.Mk(MemConsOf(x, r, m1), hp)
				}
			}
			intro {m, hp}
			cases m {
			case Inl(e):  left; exact e
			case Inr(m1): right; exact ih.mpr(And.Mk(m1, hp))
			}
		}
	}
}

@simp
theorem (xs List[A]) MemReverse(a A) Mem(a, xs.Reverse()) <-> Mem(a, xs) {
	induction xs {
	case Nil: exact IffRefl(_)
	case Cons(x, r, ih):
		app := r.Reverse().MemAppend(a, {x})
		constructor
		intro h
		cases app.mp(h) {
		case Inl(m): right; exact ih.mp(m)
		case Inr(m):
			cases m {
			case Inl(e): left; exact e
			case Inr(n): exfalso; exact n
			}
		}
		intro h
		apply app.mpr
		cases h {
		case Inl(e): right; left; exact e
		case Inr(m): left; exact ih.mpr(m)
		}
	}
}

// Membership is decidable when equality is.
func DecMem[d DecidableEq[A]](a A, xs List[A]) Decidable[Mem(a, xs)] {
	switch xs {
	case Nil:        Decidable.IsFalse(MemNil(a))
	case Cons(x, r): DecOfIff[d: OrDec[dp: DecidableEq.decEq(a, x), dq: DecMem(a, r)]](MemCons(a, x, r))
	}
}

instance MemDecidable[d DecidableEq[A], a A, xs List[A]] Decidable[Mem(a, xs)] {DecMem(a, xs)}

// All and Any.
theorem (xs List[A]) AllIff(p func(x A) Bool) xs.All(p) == true <-> forall(x A) Mem(x, xs) -> p(x) == true {
	induction xs {
	case Nil:
		constructor
		intro _, x, m; exfalso; exact m
		intro _; rfl
	case Cons(y, r, ih):
		constructor
		intro h, x, m
		var hp p(y) == true && r.All(p) == true = andEqTrueOf(p(y), r.All(p), h)
		cases m {
		case Inl(e):  rewrite e; exact hp.left
		case Inr(m1): exact ih.mp(hp.right)(x, m1)
		}
		intro h
		var h1 p(y) == true = h(y, MemConsSelf(y, r))
		var h2 r.All(p) == true = ih.mpr(func(x A, m Mem(x, r)) { h(x, MemConsOf(y, r, m)) })
		show and(p(y), r.All(p)) == true
		rewrite h1, h2
	}
}

theorem andEqTrueOf(c, b Bool, h and(c, b) == true) c == true && b == true {
	cases c {
	case false: injection h
	case true:  exact And.Mk(Eq.Refl, h)
	}
}

theorem (xs List[A]) AnyIff(p func(x A) Bool) xs.Any(p) == true <-> exists(x A) Mem(x, xs) && p(x) == true {
	induction xs {
	case Nil:
		constructor
		intro h; injection h
		intro {x, m, _}; exfalso; exact m
	case Cons(y, r, ih):
		constructor
		intro h
		cases boolCases(p(y)) {
		case Inr(t): exact Exists.Intro(y, And.Mk(MemConsSelf(y, r), t))
		case Inl(f):
			var hr r.Any(p) == true = proof {
				var h' or(p(y), r.Any(p)) == true = h
				rewrite f at h'
				exact h'
			}
			x, m, hx := ih.mp(hr)
			exact Exists.Intro(x, And.Mk(MemConsOf(y, r, m), hx))
		}
		intro {x, m, hx}
		show or(p(y), r.Any(p)) == true
		cases m {
		case Inl(e):
			rewrite e at hx
			rewrite hx
		case Inr(m1):
			rewrite ih.mpr(Exists.Intro(x, And.Mk(m1, hx)))
			cases p(y) {
			case false: rfl
			case true:  rfl
			}
		}
	}
}
