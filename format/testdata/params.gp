// Comments in parameter lists stay in them.
package params

theorem Empty(// none
) 0 == 0 { rfl }

theorem Last(x Nat, // the last
) x == x { rfl }

func f[A Type, // a type
](//first
x A, y /* block */ Nat) A { x }

type V inductive(Nat, // index
) {
	Mk[n Nat](x Nat, // field
	) : V(n)
}

theorem E() exists(x Nat, // witness
) x == 0 { exists 0 }
