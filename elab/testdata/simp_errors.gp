// errorcheck

package p

// simp (§7.8).
theorem noProgress(n, m Nat) n == m + 1 {
	simp // ERROR "simp made no progress"
}

// Not in the types of binders.
theorem binderType(n Nat, p func(n + 0 == 1) Prop) forall(h n + 0 == 1) p(h) {
	simp // ERROR "simp made no progress"
}

// Two rules that undo each other.
theorem loops(a, b Nat, h1 a == b, h2 b == a) a == b + 0 {
	simp only h1, h2 // ERROR "simp: more than 5000 rewrites: a rule may loop"
}

theorem noProgressAt(n, m Nat, h n == m + 1) False {
	simp at h // ERROR "simp made no progress at h"
}

// Injectivity needs HEq when a field's type depends on an earlier field.
type vec[A Type] inductive(n Nat) {
	Nil                     : vec[A](0)
	Cons(x A, xs vec[A](n)) : vec[A](n + 1)
}

theorem vecInj(n, x, y Nat, s, t vec[Nat](n), h vec.Cons(x, s) == vec.Cons(y, t)) x == y {
	simp at h // ERROR "simp made no progress at h"
}

// A rule about a constructor of a structure does not match other values
// of it by eta: BigMk would turn b.big() into b.v > 5.
type box struct {
	v Nat
}

func (b box) big() Prop { b.v > 5 }

@simp
theorem BigMk(n Nat) box{n}.big() <-> n > 5 { exact IffRefl(_) }

theorem usesMk(n Nat, h box{n}.big()) n > 5 {
	simp at h
	exact h
}

theorem noEta(b box, h b.big()) b.v > 5 {
	simp at h // ERROR "simp made no progress at h"
}
