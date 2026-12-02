package examples

import "std/order"

// Generic lemmas at Nat and Int.
theorem NatMaxComm(a, b Nat) order.Max(a, b) == order.Max(b, a) { exact order.MaxComm(a, b) }

theorem IntMinLe(a, b Int) order.Min(a, b) <= a { exact order.MinLeLeft(a, b) }

theorem NatLtTrans(a, b, c Nat, h1 a < b, h2 b < c) a < c { exact order.LtTrans(a, b, c, h1, h2) }

theorem IntMaxSelf(a Int) order.Max(a, a) == a { simp }

// A user type, preordered by priority: tasks of equal priority are not
// equal, so the order is not antisymmetric.
type task struct {
	name string
	prio Nat
}

type string = String

instance TaskLE LE[task] {le: func(s, t task) { s.prio <= t.prio }}

instance TaskLT LT[task] {lt: func(s, t task) { s.prio < t.prio }}

instance TaskPreorder order.Preorder[task] {
	LE:           TaskLE,
	LT:           TaskLT,
	LeRefl:       func(t task) { t.prio.LeRefl() },
	LeTrans:      func(s, t, u task, h1 s <= t, h2 t <= u) { s.prio.LeTrans(t.prio, u.prio, h1, h2) },
	LtIffLeNotLe: func(s, t task) { order.NatPreorder.LtIffLeNotLe(s.prio, t.prio) },
}

theorem TaskLtIrrefl(t task) !(t < t) { exact order.LtIrrefl(t) }

// calc chains the order of tasks through order's Trans instances.
theorem TaskChain(a, b, c, d task, h1 a <= b, h2 b < c, h3 c <= d) a < d {
	calc {
		a <= b : h1
		_ < c  : h2
		_ <= d : h3
	}
}
