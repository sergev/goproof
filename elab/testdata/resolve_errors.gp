// errorcheck

package p

type Semigroup[M Type] interface {
	op(a, b M) M
}

// No instance for Nat.
func f(a, b Nat) Nat { op(a, b) } // ERROR "cannot find an instance of Semigroup\[Nat\]"

// A search that never ends.
type Loop[A Type] interface {
	loop A
}

instance LoopLoop[A Type, l Loop[A]] Loop[A] {loop: loop}

func g() Nat { loop } // ERROR "depth limit"
