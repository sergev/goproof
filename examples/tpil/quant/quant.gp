// Theorem Proving in Lean 4, chapter "Quantifiers and Equality".
package quant

import (
	"std/classical"
	"std/eq"
)

// The universal quantifier.

theorem AllLeft[A Type](p, q func(A) Prop) (forall(x A) p(x) && q(x)) -> forall(y A) p(y) {
	exact func(h forall(x A) p(x) && q(x), y A) { h(y).left }
}

// A relation with an explicit transitivity hypothesis, and one with
// implicit arguments, which are inferred.
theorem TransExplicit[A Type, r func(A, A) Prop](trans forall(x, y, z A) r(x, y) -> r(y, z) -> r(x, z), a, b, c A, hab r(a, b), hbc r(b, c)) r(a, c) {
	exact trans(a, b, c, hab, hbc)
}

theorem TransImplicit[A Type, r func(A, A) Prop](trans forall[x, y, z A]() r(x, y) -> r(y, z) -> r(x, z), a, b, c A, hab r(a, b), hbc r(b, c)) r(a, c) {
	exact trans(hab, hbc)
}

// Reasoning with an equivalence relation.
theorem EquivChain[A Type, r func(A, A) Prop](symm forall[x, y A]() r(x, y) -> r(y, x), trans forall[x, y, z A]() r(x, y) -> r(y, z) -> r(x, z), a, b, c, d A, hab r(a, b), hcb r(c, b), hcd r(c, d)) r(a, d) {
	exact trans(trans(hab, symm(hcb)), hcd)
}

// Equality.

var [A, B Type]

theorem EqChain(a, b, c, d A, hab a == b, hcb c == b, hcd c == d) a == d {
	exact hab.Trans(hcb.Symm()).Trans(hcd)
}

theorem BetaRfl(f func(A) B, a A) (func(x A) { f(x) })(a) == f(a) {
	rfl
}

theorem FstRfl(a A, b B) Prod{a, b}.fst == a {
	rfl
}

theorem TwoPlusThree() 2 + 3 == 5 {
	rfl
}

theorem SubstDemo(a, b A, p func(A) Prop, h1 a == b, h2 p(a)) p(b) {
	exact eq.Subst(h1, h2)
}

theorem CongrDemo(a, b A, f, g func(A) Nat, h1 a == b, h2 f == g) f(a) == f(b) && f(a) == g(a) && f(a) == g(b) {
	exact {CongrArg(f, h1), eq.CongrFun(h2, a), eq.Congr(h2, h1)}
}

// The library's identities on Nat are methods of the number.
theorem NatIdentities(a, b, c Nat) a + 0 == a && a*(b+c) == a*b + a*c && (a+b)*c == a*c + b*c {
	exact {a.AddZero(), a.LeftDistrib(b, c), a.RightDistrib(b, c)}
}

theorem SquareExpand(x, y Nat) (x + y)*(x+y) == x*x + y*x + x*y + y*y {
	h1 := (x + y).LeftDistrib(x, y)
	rewrite x.RightDistrib(y, x), x.RightDistrib(y, y) at h1
	rewrite h1
	exact (x*x + y*x).AddAssoc(x*y, y*y).Symm()
}

// Calculational proofs.

theorem T(a, b, c, d, e Nat, h1 a == b, h2 b == c + 1, h3 c == d, h4 e == 1 + d) a == e {
	calc {
		a == b     : h1
		_ == c + 1 : h2
		_ == d + 1 : CongrArg(Nat.Succ, h3)
		_ == 1 + d : d.AddComm(1)
		_ == e     : h4.Symm()
	}
}

theorem TRewrite(a, b, c, d, e Nat, h1 a == b, h2 b == c + 1, h3 c == d, h4 e == 1 + d) a == e {
	calc {
		a == d + 1 : proof { rewrite h1, h2, h3 }
		_ == 1 + d : proof { rewrite Nat.AddComm }
		_ == e     : proof { rewrite h4 }
	}
}

theorem TOneRewrite(a, b, c, d, e Nat, h1 a == b, h2 b == c + 1, h3 c == d, h4 e == 1 + d) a == e {
	rewrite h1, h2, h3, Nat.AddComm, h4
}

theorem TSimp(a, b, c, d, e Nat, h1 a == b, h2 b == c + 1, h3 c == d, h4 e == 1 + d) a == e {
	simp h1, h2, h3, h4, Nat.AddComm
}

theorem TOmega(a, b, c, d, e Nat, h1 a == b, h2 b == c + 1, h3 c == d, h4 e == 1 + d) a == e {
	omega
}

// calc chains == with < and <=. The book's chain goes a = b < b + 1 <=
// c + 1 < d; a < step followed by a <= step is not elaborated correctly
// yet (see README), so this one takes <= first.
theorem CalcLt(a, b, c, d Nat, h1 a == b, h2 b <= c, h3 c + 1 < d) a < d {
	calc {
		a == b    : h1
		_ <= c    : h2
		_ < c + 1 : Nat.LtSuccSelf(c)
		_ < d     : h3
	}
}

func Divides(x, y Nat) Prop {
	exists(k Nat) k * x == y
}

theorem DividesTrans(x, y, z Nat, h1 Divides(x, y), h2 Divides(y, z)) Divides(x, z) {
	k1, d1 := h1
	k2, d2 := h2
	exists k1 * k2
	rewrite k1.MulComm(k2), k2.MulAssoc(k1, x), d1, d2
}

theorem DividesMul(x, k Nat) Divides(x, k*x) {
	exists k
}

theorem SquareCalc(x, y Nat) (x + y)*(x+y) == x*x + y*x + x*y + y*y {
	calc {
		(x + y)*(x+y) == (x+y)*x + (x+y)*y : proof { rewrite Nat.LeftDistrib }
		_ == x*x + y*x + (x+y)*y           : proof { rewrite Nat.RightDistrib }
		_ == x*x + y*x + (x*y+y*y)         : proof { rewrite Nat.RightDistrib(x, y, y) }
		_ == x*x + y*x + x*y + y*y         : proof { rewrite <-Nat.AddAssoc }
	}
}

theorem SquareRewrite(x, y Nat) (x + y)*(x+y) == x*x + y*x + x*y + y*y {
	rewrite Nat.LeftDistrib, Nat.RightDistrib, Nat.RightDistrib(x, y, y), <-Nat.AddAssoc
}

// The existential quantifier.

theorem ExistsPos() exists(x Nat) x > 0 {
	h := Nat.LtSuccSelf(0)
	exact {1, h}
}

theorem ExistsLt(x Nat, h x > 0) exists(y Nat) y < x {
	exact {0, h}
}

theorem ExistsBetween(x, y, z Nat, hxy x < y, hyz y < z) exists(w Nat) x < w && w < z {
	exact {y, hxy, hyz}
}

// The witness alone does not fix the motive: each of these proves a
// different statement with the same term.
var [g func(Nat, Nat) Nat]

theorem Gex1(hg g(0, 0) == 0) exists(x Nat) g(x, x) == x { exact {0, hg} }
theorem Gex2(hg g(0, 0) == 0) exists(x Nat) g(x, 0) == x { exact {0, hg} }
theorem Gex3(hg g(0, 0) == 0) exists(x Nat) g(0, 0) == x { exact {0, hg} }
theorem Gex4(hg g(0, 0) == 0) exists(x Nat) g(x, x) == 0 { exact {0, hg} }

var [p, q func(A) Prop]

// Exists.Elim of the book is a switch, or destructuring.
theorem ExistsSwapSwitch(h exists(x A) p(x) && q(x)) exists(x A) q(x) && p(x) {
	exact switch h {
	case Intro(w, hw): Exists.Intro(w, And{hw.right, hw.left})
	}
}

theorem ExistsSwapLet(h exists(x A) p(x) && q(x)) exists(x A) q(x) && p(x) {
	w, hpw, hqw := h
	exact {w, hqw, hpw}
}

theorem ExistsSwapIntro() (exists(x A) p(x) && q(x)) -> exists(x A) q(x) && p(x) {
	intro {w, hpw, hqw}
	exact {w, hqw, hpw}
}

func IsEven(a Nat) Prop {
	exists(b Nat) a == 2 * b
}

theorem EvenPlusEven(a, b Nat, h1 IsEven(a), h2 IsEven(b)) IsEven(a + b) {
	w1, hw1 := h1
	w2, hw2 := h2
	exists w1 + w2
	calc {
		a + b == 2*w1 + 2*w2 : proof { rewrite hw1, hw2 }
		_ == 2 * (w1+w2)     : proof { rewrite Nat.LeftDistrib(2, w1, w2) }
	}
}

// Classical: not every x fails p, so some x satisfies it.
theorem ExistsOfNotAllNot(h !forall(x A) !p(x)) exists(x A) p(x) {
	exact classical.ByContradiction(
		func(h1 !exists(x A) p(x)) {
			h(func(x A, h3 p(x)) { h1({x, h3}) })
		},
	)
}

// More on the proof language: chains of <=.
theorem ChainLe(f func(Nat) Nat, h forall(x Nat) f(x) <= f(x+1)) f(0) <= f(3) {
	h01 := h(0)
	h02 := Nat.LeTrans(_, _, _, h01, h(1))
	exact Nat.LeTrans(_, _, _, h02, h(2))
}

theorem LeAntisymmChain(f func(Nat) Nat, h forall(x Nat) f(x) <= f(x+1)) f(0) >= f(1) -> f(1) >= f(2) -> f(0) == f(2) {
	intro h10, h21
	h20 := Nat.LeTrans(_, _, _, h21, h10)
	h02 := Nat.LeTrans(_, _, _, h(0), h(1))
	exact f(0).LeAntisymm(f(2), h02, h20)
}
