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

// A list that spans lines has a parameter group per line, and a chain
// broken after its operators indents its continuation lines once.
theorem Long(a, b Nat,
	h a == b, g b == a) a == b &&
b == a &&
	a == a {
	exact {h, g, rfl}
}

func Short(
	n Nat) Nat { n }
