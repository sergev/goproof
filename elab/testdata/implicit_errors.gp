// errorcheck

package p

// An implicit argument that nothing determines.
func a() Prop { List.Nil == List.Nil } // ERROR "cannot infer the implicit argument A of List.Nil"

// A hole.
func h() Nat { _ } // ERROR "cannot infer the hole"

// A parameter type.
theorem t() forall(x) x == x { exact func(x) { Refl } } // ERROR "cannot infer the type of x"

// A universe level.
func T[u Level]() Sort(u + 1) { Sort(u) }
func useT() Prop { T == T } // ERROR "cannot determine universe level u of T: give it as T\[u: …\]"

// The signature is settled before the body, which cannot change it.
func s(xs List[_]) List[Nat] { xs } // ERROR "cannot infer the implicit argument A of List"

// Constructor types.
type W inductive {
	Mk(x List[_]) // ERROR "cannot infer the implicit argument A of List"
}

// Index types.
type I inductive(n _) { // ERROR "cannot infer the hole"
	Mk : I(0)
}

// Two problems in one constraint.
func two() Nat { List.Cons(_, Nil) } // ERROR "type mismatch"
