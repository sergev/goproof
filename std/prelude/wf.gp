package prelude

// Well-founded recursion (spec §6.9). A function with a decreasing clause
// is compiled to WellFounded.Fix, with a proof that its measure's order
// is well-founded. Everything here is proved without axioms, so that
// such functions compute (§8.3).

var (
	[u, v Level]
	[A Sort(u)]
	[r func(a, b A) Prop]
	[z A]
)

// Accessibility: x is accessible if every y with r(y, x) is.
type Acc inductive(x A) Prop {
	Intro(h forall(y A) r(y, x) -> Acc[A, r](y)) : Acc[A, r](x)
}

// A relation is well-founded if every value is accessible.
type WellFounded struct Prop {
	apply forall(a A) Acc[A, r](a)
}

// The accessible values below an accessible value.
theorem (a Acc[A, r](z)) Inv() forall(y A) r(y, z) -> Acc[A, r](y) {
	exact switch a {
	case Intro(h): h
	}
}

// Fix for one accessible value: F computes the result for x from the
// results for the values below it.
func (a Acc[A, r](z)) Fix[C func(a A) Sort(v)](F func(x A, ih func(y A, h r(y, x)) C(y)) C(x)) C(z) {
	Acc.Rec[motive: func(x A, a Acc[A, r](x)) { C(x) }](func[x1 A](h forall(y A) r(y, x1) -> Acc[A, r](y), ih func(y A, hy r(y, x1)) C(y)) { F(x1, ih) }, a)
}

theorem (a Acc[A, r](z)) FixEq[C func(a A) Sort(v)](F func(x A, ih func(y A, h r(y, x)) C(y)) C(x)) a.Fix[C: C](F) == F(z, func(y A, h r(y, z)) { a.Inv()(y, h).Fix[C: C](F) }) {
	exact switch a {
	case Intro(_): Eq.Refl
	}
}

// Fix defines a function by well-founded recursion: F computes the result
// for x from the results for the values below it.
func (hwf WellFounded[A, r]) Fix[C func(a A) Sort(v)](F func(x A, ih func(y A, h r(y, x)) C(y)) C(x), x A) C(x) {
	hwf.apply(x).Fix[C: C](F)
}

// The unfolding of Fix.
theorem (hwf WellFounded[A, r]) FixEq[C func(a A) Sort(v)](F func(x A, ih func(y A, h r(y, x)) C(y)) C(x), x A) hwf.Fix[C: C](F, x) == F(x, func(y A, h r(y, x)) { hwf.Fix[C: C](F, y) }) {
	exact hwf.apply(x).FixEq[C: C](F)
}

// The inverse image of a relation on B under f.
func InvImage[B Sort(v)](rb func(a, b B) Prop, f func(a A) B) func(a, b A) Prop {
	func(a, b A) { rb(f(a), f(b)) }
}

theorem InvImageAcc[B Sort(v)](rb func(a, b B) Prop, f func(a A) B, b B, ac Acc[B, rb](b)) forall(a A) f(a) == b -> Acc[A, InvImage(rb, f)](a) {
	exact Acc.Rec[motive: func(b B, ac Acc[B, rb](b)) { forall(a A) f(a) == b -> Acc[A, InvImage(rb, f)](a) }](
		func[x B](h forall(y B) rb(y, x) -> Acc[B, rb](y), ih func(y B, hy rb(y, x)) forall(a A) f(a) == y -> Acc[A, InvImage(rb, f)](a)) {
			func(a A, e f(a) == x) {
				Acc.Intro(
					func(y A, hy rb(f(y), f(a))) {
						ih(
							f(y),
							switch e {
							case Refl: hy
							},
							y,
							Eq.Refl,
						)
					},
				)
			}
		},
		ac,
	)
}

// The inverse image of a well-founded relation is well-founded.
theorem InvImageWf[B Sort(v)](rb func(a, b B) Prop, f func(a A) B, h WellFounded[B, rb]) WellFounded[A, InvImage(rb, f)] {
	exact {func(a A) { InvImageAcc(rb, f, f(a), h.apply(f(a)), a, Eq.Refl) }}
}

// The lexicographic order on pairs.
type Lex[w1, w2 Level, X Type(w1), Y Type(w2), rx func(a, b X) Prop, ry func(a, b Y) Prop] inductive(p, q Prod[X, Y]) Prop {
	Left(a1, a2 X, b1, b2 Y, h rx(a1, a2)) : Lex[X, Y, rx, ry]({a1, b1}, {a2, b2})
	Right(a X, b1, b2 Y, h ry(b1, b2))     : Lex[X, Y, rx, ry]({a, b1}, {a, b2})
}

theorem LexAcc[w1, w2 Level, X Type(w1), Y Type(w2), rx func(a, b X) Prop, ry func(a, b Y) Prop](a X, aca Acc[X, rx](a), acb forall(b Y) Acc[Y, ry](b)) forall(b Y) Acc[Prod[X, Y], Lex[X, Y, rx, ry]]({a, b}) {
	exact Acc.Rec[motive: func(a X, aca Acc[X, rx](a)) { forall(b Y) Acc[Prod[X, Y], Lex[X, Y, rx, ry]]({a, b}) }](
		func[xa X](ha forall(y X) rx(y, xa) -> Acc[X, rx](y), iha func(y X, hy rx(y, xa)) forall(b Y) Acc[Prod[X, Y], Lex[X, Y, rx, ry]]({y, b})) {
			func(b Y) {
				Acc.Rec[motive: func(b Y, acb Acc[Y, ry](b)) { Acc[Prod[X, Y], Lex[X, Y, rx, ry]]({xa, b}) }](
					func[xb Y](hb forall(y Y) ry(y, xb) -> Acc[Y, ry](y), ihb func(y Y, hy ry(y, xb)) Acc[Prod[X, Y], Lex[X, Y, rx, ry]]({xa, y})) {
						Acc.Intro(
							func(p Prod[X, Y], lt Lex[X, Y, rx, ry](p, {xa, xb})) {
								switch lt {
								case Left(a1, _, b1, _, h): iha(a1, h, b1)
								case Right(_, b1, _, h):    ihb(b1, h)
								}
							},
						)
					},
					acb(b),
				)
			}
		},
		aca,
	)
}

// The lexicographic order of well-founded relations is well-founded.
theorem LexWf[w1, w2 Level, X Type(w1), Y Type(w2), rx func(a, b X) Prop, ry func(a, b Y) Prop](hx WellFounded[X, rx], hy WellFounded[Y, ry]) WellFounded[Prod[X, Y], Lex[X, Y, rx, ry]] {
	exact {
		func(p Prod[X, Y]) {
			switch p {
			case {a, b}: LexAcc(a, hx.apply(a), hy.apply, b)
			}
		},
	}
}

// Dependent pairs in any universe, which pack the parameters of a function
// defined by well-founded recursion.
type PSigma[w1, w2 Level, X Sort(w1), Y func(x X) Sort(w2)] struct Sort(max(max(1, w1), w2)) {
	fst X
	snd Y(fst)
}

// Sums of types in any universe, for mutual well-founded recursion.
type PSum[w1, w2 Level, X Sort(w1), Y Sort(w2)] inductive Sort(max(max(1, w1), w2)) {
	Inl(a X)
	Inr(b Y)
}

// The order of the natural numbers, as a relation.
func (a Nat) Lt(b Nat) Prop { a < b }

theorem (n Nat) LeRefl() n <= n {
	exact switch n {
	case Zero:    Eq.Refl
	case Succ(k): k.LeRefl()
	}
}

theorem (i Nat) LeStep(j Nat, h i <= j) i <= j + 1 {
	exact switch i, j {
	case Zero, _:          Eq.Refl
	case Succ(_), Zero:    Bool.NoConfusion(h)
	case Succ(a), Succ(b): a.LeStep(b, h)
	}
}

theorem (i Nat) LeTrans(j, k Nat, h1 i <= j, h2 j <= k) i <= k {
	exact switch i, j, k {
	case Zero, _, _:                Eq.Refl
	case Succ(_), Zero, _:          Bool.NoConfusion(h1)
	case Succ(_), Succ(_), Zero:    Bool.NoConfusion(h2)
	case Succ(a), Succ(b), Succ(c): a.LeTrans(b, c, h1, h2)
	}
}

// A successor is larger.
theorem (n Nat) LtSuccSelf() n < n + 1 { exact (n + 1).LeRefl() }

theorem (i Nat) LtSucc(j Nat, h i < j) i < j + 1 { exact (i + 1).LeStep(j, h) }

theorem (i Nat) CongrSucc(j Nat, e i == j) i + 1 == j + 1 {
	exact switch e {
	case Refl: Eq.Refl
	}
}

// By the decision of i < j, which computes at once on literals, so that
// evaluation through AccLt takes a step per level (§8.3).
theorem (i Nat) LtSuccCases(j Nat, h i < j + 1) i < j || j == i {
	exact switch BoolDec[Nat.Ble(i+1, j)] {
	case IsTrue(l):  Or.Inl(l)
	case IsFalse(n): Or.Inr(j.LeAntisymm(i, j.LeOfSuccLeSucc(i, (i+1).NatLtOfNotLe(j, n)), i.LeOfSuccLeSucc(j, h)))
	}
}

theorem (n Nat) AccLt() forall(m Nat) m < n -> Acc[Nat, Nat.Lt](m) {
	exact switch n {
	case Zero:    func(m Nat, h m < 0) { Bool.NoConfusion(h) }
	case Succ(k): func(m Nat, h m < k + 1) {
			switch m.LtSuccCases(k, h) {
			case Inl(l): k.AccLt()(m, l)
			case Inr(e): switch e {
				case Refl: Acc.Intro(k.AccLt())
				}
			}
		}
	}
}

// WfGen puts 2^k layers of Acc.Intro in front of the accessibility
// proofs of h, made as they are needed (Coq's Acc_intro_generator).
// Evaluation by well-founded recursion unfolds these, at a cost that
// grows with k, instead of h's proofs, whose cost may grow with the
// values: AccLt(n) takes n steps. The elaborator uses WfGen(64, …).
theorem WfGen(k Nat, h WellFounded[A, r]) WellFounded[A, r] {
	exact switch k {
	case Zero:    h
	case Succ(j): {func(x A) { Acc.Intro(func(y A, _ r(y, x)) { WfGen(j, WfGen(j, h)).apply(y) }) }}
	}
}

// < is well-founded on the natural numbers.
theorem NatLtWf() WellFounded[Nat, Nat.Lt] { exact {func(n Nat) { Acc.Intro(n.AccLt()) }} }
