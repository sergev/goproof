// errorcheck

package p

type Box[A Type] inductive {
	Empty
	Full(x A)
}

// §5.6: an implicit argument that cannot be inferred.
func emptyEq() Prop { Box.Empty == Box.Empty } // ERROR "cannot infer the implicit argument A of Box.Empty"

// §5.1: an unsolved hole.
func hole() Nat { _ } // ERROR "cannot infer|unsolved"

// §5.2: a universe level that nothing determines.
func T[u Level]() Sort(u + 1) { Sort(u) }
func useT() Prop { T == T } // ERROR "universe level u"

// §6.4: a parameter may not shadow a variable.
var [B Type]
func shadow(B Nat) Nat { B } // ERROR "shadows variable B"

// §6.4: a variable may not be used only in a body.
var k Nat
func bodyOnly() Nat { k } // ERROR "variable k .* only in the body"
