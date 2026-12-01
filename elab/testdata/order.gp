// errorcheck

package p

// Recursion that does not terminate.
func f(n Nat) Nat { f(n) } // ERROR "cannot prove termination of f"

func even(n Nat) Bool { odd(n) } // ERROR "cannot prove termination of even"
func odd(n Nat) Bool { even(n) }

// A declaration that uses a failed one is skipped silently.
func useF() Nat { f(0) }

// A cycle may not mix types and functions (§6.2).
type Loop inductive { // ERROR "cycle mixes types and functions: Loop, Wrap"
	Mk(n Nat, w Wrap(n))
}

func Wrap(n Nat) Type { Loop }

// Nor go through an axiom or an alias.
axiom Ax(h Ax) Prop       // ERROR "invalid recursion through axiom Ax"
type Fun = func(Fun) Prop // ERROR "invalid recursion through type Fun"

// Local names shadow package names: no recursion here.
func g(g Nat) Nat { g }
func h(n Nat) Nat { func(h Nat) { h }(n) }

// Mutual inductive types are a group.
type Tree inductive {
	Node(f Forest)
}

type Forest inductive {
	Nil
	Cons(t Tree, rest Forest)
}
