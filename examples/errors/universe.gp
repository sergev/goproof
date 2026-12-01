// errorcheck

package p

// §8.3: there is no Type : Type.
func typeInType() Type { Type }               // ERROR "Type\(1\)"

// §8.4: a field may not live in a larger universe than its type.
type Big inductive Type {
    Mk(t Type)                                // ERROR "universe"
}
