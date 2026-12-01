// errorcheck

package p

type Box[A Type] inductive {
    Empty
    Full(x A)
}

// §5.6: an implicit argument that cannot be inferred.
#check Box.Empty                              // ERROR "cannot infer A"

// §5.1: an unsolved hole.
func hole() Nat { _ }                         // ERROR "cannot infer|unsolved"

// §5.2: a universe level that nothing determines.
func T[u Level]() Sort(u + 1) { Sort(u) }
#check T                                      // ERROR "universe level u"
