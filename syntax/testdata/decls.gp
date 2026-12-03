// Package decls covers every kind of declaration.
package decls

import "std/nat"
import (
	n "std/nat"
	. "std/logic"
	_ "std/inst"
)

var [A Type]
var [u, v Level]
var (
	xs, ys List[A]
	[M Monoid]
)

// Add adds.
@simp
func add(m, n Nat) Nat decreasing n {
	m
}

func (xs List[A]) length() Nat { 0 }

theorem (h a == b) Symm() b == a { rfl }

axiom Choice[A Sort(u)](h Nonempty(A)) A

axiom (p Point) OnLine(L Line) Prop

type Set[A Type] = func(A) Prop

type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

type Pos struct {
	n Nat
	h n > 0
}

type Monoid[M Type] interface {
	Semigroup[M]
	one M
	mulOne(a M) mul(a, one) == a
}

@priority(50)
instance ListMonoid[A Type] Monoid[List[A]] {
	Semigroup: s,
	one:       Nil,
}

#check add

// Composite literals in theorem statements.
theorem LitStart(x Nat) List[Nat]{x} != {} { simp }

theorem LitSel() Point{1, 2}.x == 1 { rfl }

theorem LitEnd(p Point) p == Point{0, 0} -> p.x == 0 { intro h; rewrite h }

theorem LitAnon(xs List[Nat]) xs == {} || xs != {} { auto }

theorem LitBody(p Point) p.x == p.x { rfl } // comment

func litMeasure(m, n Nat) Nat decreasing {m, n} { 0 }

func litMeasureProof(m, n Nat) Nat decreasing Pair{m, n} proof { omega } { 0 }
