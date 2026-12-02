// Theorem Proving in Lean 4, chapter "Axioms and Computation". The axioms
// are those of the standard library: Propext (std/logic), Quot.Sound
// (built in), and Choice (std/classical).
package axioms

import (
	"std/classical"
	"std/logic"
)

// Propositional extensionality.

theorem Thm1(a, b, c, d, e Prop, h a <-> b) (c && a && d -> e) <-> (c && b && d -> e) {
	rewrite logic.Propext(h)
}

theorem Thm2(a, b Prop, p func(Prop) Prop, h a <-> b, h1 p(a)) p(b) {
	rewrite <-logic.Propext(h)
	exact h1
}

// Function extensionality: sets as predicates.

type Set[A Type] = func(A) Prop

var [A Type]

func Mem(x A, s Set[A]) Prop { s(x) }

theorem SetExt[s, t Set[A]](h forall(x A) Mem(x, s) <-> Mem(x, t)) s == t {
	exact logic.Funext(func(x A) { logic.Propext(h(x)) })
}

func Empty() Set[A] { func(_ A) { False } }

func Inter(s, t Set[A]) Set[A] { func(x A) { Mem(x, s) && Mem(x, t) } }

theorem InterSelf(s Set[A]) Inter(s, s) == s {
	apply SetExt
	intro x
	constructor
	{ intro {h, _}; exact h }
	{ intro h; exact {h, h} }
}

theorem InterEmpty(s Set[A]) Inter(s, Empty) == Empty {
	apply SetExt
	intro x
	constructor
	{ intro {_, h}; exact h }
	{ intro h; contradiction }
}

theorem EmptyInter(s Set[A]) Inter(Empty, s) == Empty {
	apply SetExt
	intro x
	constructor
	{ intro {h, _}; exact h }
	{ intro h; contradiction }
}

theorem InterComm(s, t Set[A]) Inter(s, t) == Inter(t, s) {
	apply SetExt
	intro x
	constructor
	all { intro {h1, h2}; exact {h2, h1} }
}

// An equation proved with an axiom blocks computation: Val does not
// reduce to 0, since the kernel cannot unfold FEqG to Eq.Refl.

func F(x Nat) Nat { x }
func G(x Nat) Nat { 0 + x }

theorem FEqG() F == G {
	exact logic.Funext(func(x Nat) { x.ZeroAdd().Symm() })
}

func Val() Nat { Eq.Rec[motive: func(_ func(Nat) Nat, _ F == _) { Nat }](0, FEqG) }

#reduce Val

// Quotients.

func Mod7Rel(x, y Nat) Prop { x % 7 == y % 7 }

#check Quot(Mod7Rel)
#check Quot.Mk(Mod7Rel, 4)

func Div7(x Nat) Bool { decide(x % 7 == 0) }

theorem Div7Respects(x, y Nat, h Mod7Rel(x, y)) Div7(x) == Div7(y) {
	unfold Div7
	rewrite h
}

// The computation principle: Quot.Lift on Quot.Mk reduces.
theorem LiftMk(x Nat) Quot.Lift(Div7, Div7Respects, Quot.Mk(Mod7Rel, x)) == Div7(x) {
	rfl
}

// Setoids, as an interface.

type Equivalence[T Type, r func(T, T) Prop] struct Prop {
	refl  forall(x T) r(x, x)
	symm  forall[x, y T]() r(x, y) -> r(y, x)
	trans forall[x, y, z T]() r(x, y) -> r(y, z) -> r(x, z)
}

type Setoid[T Type] interface {
	r(x, y T) Prop
	iseqv Equivalence[T, r]
}

func Quotient(s Setoid[A]) Type { Quot(s.r) }

// Unordered pairs.

var [p1, p2, p3 Prod[A, A]]

func Eqv(q1, q2 Prod[A, A]) Prop {
	(q1.fst == q2.fst && q1.snd == q2.snd) || (q1.fst == q2.snd && q1.snd == q2.fst)
}

theorem EqvRefl(p Prod[A, A]) Eqv(p, p) {
	exact Or.Inl({Eq.Refl, Eq.Refl})
}

theorem EqvSymm(h Eqv(p1, p2)) Eqv(p2, p1) {
	cases h {
	case Inl(h): left; exact {h.left.Symm(), h.right.Symm()}
	case Inr(h): right; exact {h.right.Symm(), h.left.Symm()}
	}
}

theorem EqvTrans(h1 Eqv(p1, p2), h2 Eqv(p2, p3)) Eqv(p1, p3) {
	cases h1 {
	case Inl(h1):
		cases h2 {
		case Inl(h2): left; exact {h1.left.Trans(h2.left), h1.right.Trans(h2.right)}
		case Inr(h2): right; exact {h1.left.Trans(h2.left), h1.right.Trans(h2.right)}
		}
	case Inr(h1):
		cases h2 {
		case Inl(h2): right; exact {h1.left.Trans(h2.right), h1.right.Trans(h2.left)}
		case Inr(h2): left; exact {h1.left.Trans(h2.right), h1.right.Trans(h2.left)}
		}
	}
}

instance UProdSetoid Setoid[Prod[A, A]] {
	r:     Eqv,
	iseqv: {
		EqvRefl,
		func[x, y Prod[A, A]](h Eqv(x, y)) { EqvSymm(h) },
		func[x, y, z Prod[A, A]](h1 Eqv(x, y), h2 Eqv(y, z)) { EqvTrans(h1, h2) },
	},
}

func UProd(T Type) Type { Quotient(UProdSetoid[T]) }

func MkU(a1, a2 A) UProd(A) { Quot.Mk(Eqv, Prod{a1, a2}) }

theorem MkEqMk(a1, a2 A) MkU(a1, a2) == MkU(a2, a1) {
	exact Quot.Sound(Or.Inr({Eq.Refl, Eq.Refl}))
}

func MemFn(x A, p Prod[A, A]) Prop { x == p.fst || x == p.snd }

// rewrite with e.left, whose left side is p1.fst, would also match p2.fst
// (see README), so the equations are chained by hand.
theorem MemRespects(x A, h Eqv(p1, p2)) MemFn(x, p1) == MemFn(x, p2) {
	apply logic.Propext
	cases h {
	case Inl(e):
		constructor
		{
			intro h
			cases h {
			case Inl(hx): left; exact hx.Trans(e.left)
			case Inr(hx): right; exact hx.Trans(e.right)
			}
		}
		{
			intro h
			cases h {
			case Inl(hx): left; exact hx.Trans(e.left.Symm())
			case Inr(hx): right; exact hx.Trans(e.right.Symm())
			}
		}
	case Inr(e):
		constructor
		{
			intro h
			cases h {
			case Inl(hx): right; exact hx.Trans(e.left)
			case Inr(hx): left; exact hx.Trans(e.right)
			}
		}
		{
			intro h
			cases h {
			case Inl(hx): right; exact hx.Trans(e.right.Symm())
			case Inr(hx): left; exact hx.Trans(e.left.Symm())
			}
		}
	}
}

func MemU(x A, u UProd(A)) Prop {
	Quot.Lift(MemFn(x), func(q1, q2 Prod[A, A], h Eqv(q1, q2)) { MemRespects(x, h) }, u)
}

theorem MemMkLeft(x, y A) MemU(x, MkU(x, y)) { exact Or.Inl(Eq.Refl) }

theorem MemMkRight(x, y A) MemU(y, MkU(x, y)) { exact Or.Inr(Eq.Refl) }

theorem MemOrMemOfMemMk(x, y, z A, h MemU(z, MkU(x, y))) z == x || z == y { exact h }

// Function extensionality from quotients: the book's calculation.
theorem FunextQuot[B func(A) Type](f1, f2 func(x A) B(x), h forall(x A) f1(x) == f2(x)) f1 == f2 {
	eqv := func(f, g func(x A) B(x)) { forall(x A) f(x) == g(x) }
	app := func(q Quot(eqv), x A) { Quot.Lift(func(k func(x A) B(x)) { k(x) }, func(k1, k2 func(x A) B(x), e eqv(k1, k2)) { e(x) }, q) }
	calc {
		f1 == app(Quot.Mk(eqv, f1)) : Eq.Refl
		_ == app(Quot.Mk(eqv, f2))  : CongrArg(app, Quot.Sound[r: eqv](h))
		_ == f2                     : Eq.Refl
	}
}

// Choice.

theorem NonemptyIff() Nonempty[A] <-> exists(x A) True {
	constructor
	{
		intro h; cases h {
		case Intro(x): exact {x, True.Intro}
		}
	}
	{ intro {x, _}; exact Nonempty.Intro(x) }
}

#check classical.Choice
#check classical.IndefiniteDescription
#check classical.Choose
#check classical.ChooseSpec

type Inhabited[T Type] interface {
	Default T
}

func InhabitedOfNonempty(h Nonempty[A]) Inhabited[A] {
	classical.Choice(
		switch h {
		case Intro(x): Nonempty.Intro(Inhabited[A]{x})
		},
	)
}

// The law of the excluded middle, by Diaconescu's argument, as in
// std/classical's Em.
theorem Em(q Prop) q || !q {
	var exU exists(x Prop) x == True || q = {True, Or.Inl(Eq.Refl)}
	var exV exists(x Prop) x == False || q = {False, Or.Inl(Eq.Refl)}
	u := classical.Choose(exU)
	v := classical.Choose(exV)
	var uDef u == True || q = classical.ChooseSpec(exU)
	var vDef v == False || q = classical.ChooseSpec(exV)
	var notUvOrP u != v || q = proof {
		cases uDef {
		case Inr(h): right; exact h
		case Inl(hut):
			cases vDef {
			case Inr(h): right; exact h
			case Inl(hvf):
				left
				intro huv
				rewrite hut, hvf at huv
				rewrite <-huv
				exact True.Intro
			}
		}
	}
	var pImpliesUv q -> u == v = proof {
		intro hp
		var hpred func(x Prop) { x == True || q } == func(x Prop) { x == False || q } = proof {
			apply logic.Funext
			intro x
			exact logic.Propext(Iff{func(_ x == True || q) { Or.Inr(hp) }, func(_ x == False || q) { Or.Inr(hp) }})
		}
		exact ChooseEq(hpred, exU, exV)
	}
	cases notUvOrP {
	case Inl(hne): right; exact logic.Mt(pImpliesUv, hne)
	case Inr(h):   left; exact h
	}
}

// Equal properties choose the same element, as in std/classical.
theorem ChooseEq[u Level, X Sort(u), q1, q2 func(X) Prop](h q1 == q2, e1 exists(x X) q1(x), e2 exists(x X) q2(x)) classical.Choose(e1) == classical.Choose(e2) {
	exact switch h {
	case Refl: Eq.Refl
	}
}

theorem PropComplete(q Prop) q == True || q == False {
	cases Em(q) {
	case Inl(ha): left; exact logic.Propext(Iff{func(_ q) { True.Intro }, func(_ True) { ha }})
	case Inr(hn): right; exact logic.Propext(Iff{hn, func(h False) { switch h {} }})
	}
}

// Every proposition is decidable, classically. Priority 0 keeps the
// prelude's instances first.
@priority(0)
instance PropDecidable[q Prop] Decidable[q] {
	classical.Choice(
		switch classical.Em(q) {
		case Inl(h): Nonempty.Intro(Decidable.IsTrue(h))
		case Inr(h): Nonempty.Intro(Decidable.IsFalse(h))
		},
	),
}

// A left inverse of an injective function.

func Linv[B Type, _ Inhabited[A]](f func(A) B, y B) A {
	if ex := exists(x A) f(x) == y { classical.Choose(ex) } else { Default }
}

theorem DitePos[B Type, cond Prop](d Decidable[cond], t func(h cond) B, e func(h !cond) B, hc cond) Dite(cond, d, t, e) == t(hc) {
	cases d {
	case IsFalse(hn): contradiction
	case IsTrue(_):   rfl
	}
}

theorem LinvCompSelf[B Type, _ Inhabited[A]](f func(A) B, inj forall[x, y A]() f(x) == f(y) -> x == y) (func(x A) { Linv(f, f(x)) }) == (func(x A) { x }) {
	apply logic.Funext
	intro x
	var ex exists(x1 A) f(x1) == f(x) = {x, Eq.Refl}
	unfold Linv
	rewrite DitePos(_, _, _, ex)
	exact inj(classical.ChooseSpec(ex))
}
