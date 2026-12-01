// errorcheck

package p

// §8.3: there is no Type : Type.
func typeInType() Type { Type } // ERROR "Type\(1\)"

// §5.2: an explicit level argument must fit: Nat is not in Sort(0).
func id[u Level, A Sort(u)](x A) A { x }

#check id[u: 0](Nat) // ERROR "type mismatch|universe"

// §8.4: a field may not live in a larger universe than its type.
type Big inductive Type {
	Mk(t Type) // ERROR "universe"
}
