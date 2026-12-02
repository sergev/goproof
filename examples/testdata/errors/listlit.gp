// errorcheck

package p

// §5.9: the elements of a list literal have no keys.
func keyed() List[Nat] { List[Nat]{x: 1} } // ERROR "a list literal has no keys"

// §5.9: every element has the element type.
func wrong() List[Nat] { List[Nat]{1, true} } // ERROR "type mismatch"

// §5.9: an empty literal needs its element type.
func empty() Prop { List{} == List{} } // ERROR "cannot infer"
