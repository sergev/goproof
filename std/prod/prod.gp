// Package prod proves facts about pairs and dependent pairs, and defines
// Swap and Map on pairs.
package prod

var (
	[u, v, w, w2 Level]
	[A Type(u)]
	[B Type(v)]
	[C Type(w)]
	[D Type(w2)]
)

// The pair in the other order.
func (p Prod[A, B]) Swap() Prod[B, A] { Prod.Mk(p.snd, p.fst) }

// f on the first component, g on the second.
func (p Prod[A, B]) Map(f func(a A) C, g func(b B) D) Prod[C, D] { Prod.Mk(f(p.fst), g(p.snd)) }

// Projections.
@simp
theorem FstMk(a A, b B) Prod.Mk(a, b).fst == a { rfl }

@simp
theorem SndMk(a A, b B) Prod.Mk(a, b).snd == b { rfl }

@simp
theorem (p Prod[A, B]) MkFstSnd() Prod.Mk(p.fst, p.snd) == p { rfl }

// Pairs are equal when their components are.
theorem (p Prod[A, B]) Ext(q Prod[A, B], h1 p.fst == q.fst, h2 p.snd == q.snd) p == q {
	cases p {
	case Mk(a, b):
		cases q {
		case Mk(c, d):
			var e1 a == c = h1
			var e2 b == d = h2
			subst e1
			subst e2
			rfl
		}
	}
}

@simp
theorem MkIff(a, c A, b, d B) Prod.Mk(a, b) == Prod.Mk(c, d) <-> a == c && b == d {
	constructor
	intro h
	injection h as e1, e2
	exact And.Mk(e1, e2)
	intro {e1, e2}
	rewrite e1, e2
}

// Swap and Map.
@simp
theorem SwapMk(a A, b B) Prod.Mk(a, b).Swap() == Prod.Mk(b, a) { rfl }

@simp
theorem (p Prod[A, B]) SwapSwap() p.Swap().Swap() == p { rfl }

@simp
theorem (p Prod[A, B]) FstSwap() p.Swap().fst == p.snd { rfl }

@simp
theorem (p Prod[A, B]) SndSwap() p.Swap().snd == p.fst { rfl }

@simp
theorem MapMk(a A, b B, f func(a A) C, g func(b B) D) Prod.Mk(a, b).Map(f, g) == Prod.Mk(f(a), g(b)) { rfl }

@simp
theorem (p Prod[A, B]) MapId() p.Map(func(a A) { a }, func(b B) { b }) == p { rfl }

// Dependent pairs are equal when their first components are, and their
// second ones are, across the first equation.
theorem SigmaExt[P func(a A) Type(v)](s, t Sigma[A, P], h1 s.fst == t.fst, h2 HEq[P(s.fst), s.snd](P(t.fst), t.snd)) s == t {
	cases s {
	case Mk(a, x):
		cases t {
		case Mk(b, y):
			var e1 a == b = h1
			subst e1
			var e2 x == y = h2.ToEq()
			subst e2
			rfl
		}
	}
}

@simp
theorem SigmaMkFstSnd[P func(a A) Type(v)](s Sigma[A, P]) Sigma.Mk[B: P](s.fst, s.snd) == s { rfl }
