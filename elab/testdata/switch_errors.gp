// errorcheck

package p

func pred(n Nat) Nat {
	switch n { // ERROR "missing case (Zero|0)"
	case Succ(k): k
	}
}

func both(m, n Nat) Nat {
	switch m, n { // ERROR "missing case _ \+ 1, 0"
	case Zero, _:    0
	case _, Succ(k): k
	}
}

func deep(xs List[Nat]) Nat {
	switch xs { // ERROR "missing case Cons\(_, Cons\(_, _\)\)"
	case Nil:          0
	case Cons(_, Nil): 1
	}
}

func twice(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): k
	case Succ(_): 1 // ERROR "case can never match"
	}
}

func late(n Nat) Nat {
	switch n {
	default:   0
	case Zero: 1 // ERROR "case can never match"
	}
}

func alt(m, n Nat) Nat {
	switch m, n {
	case Zero, k | Succ(_), Zero: 0 // ERROR "same names"
	default:                      1
	}
}

func types(xs List[Nat], b Bool) Nat {
	switch xs, b {
	case Cons(k, _), _ | Nil, k: 0 // ERROR "alternatives bind k with different types"
	default:                     1
	}
}

func count(n Nat) Nat {
	switch n {
	case Zero, Zero: 0 // ERROR "2 patterns for 1 value"
	default:         1
	}
}

func fields(n Nat) Nat {
	switch n {
	case Succ(a, b): 0 // ERROR "Succ has 1 field, but the pattern gives 2"
	default:         1
	}
}

func other(n Nat) Nat {
	switch n {
	case List.Nil: 0 // ERROR "constructor of another type"
	default:       1
	}
}

func notCtor(n Nat) Nat {
	switch n {
	case Foo(k): 0 // ERROR "Foo is not a constructor of Nat"
	default:     1
	}
}

func dup(m, n Nat) Nat {
	switch m, n {
	case k, k: 0 // ERROR "k is bound twice"
	}
}

func notInductive(f func(n Nat) Nat) Nat {
	switch f {
	case Succ(k): 0 // ERROR "Succ is not a constructor of Nat -> Nat"
	}
}

func anon(n Nat) Nat {
	switch n {
	case {k}: k // ERROR "not a single-constructor type"
	}
}

// §8.4: a proof of a disjunction cannot produce data.
func side(h True || True) Bool {
	switch h { // ERROR "Prop"
	case Inl(_): true
	case Inr(_): false
	}
}

func lit(n Nat) Bool {
	switch n { // ERROR "missing case 1"
	case 0:     true
	case k + 2: false
	}
}

func lit2(n Nat) Bool {
	switch n { // ERROR "missing case _ \+ 3"
	case 0 | 1 | 2: true
	}
}

func wrongLit(b Bool) Bool {
	switch b {
	case 0:  true // ERROR "nat pattern for a value of type Bool"
	default: false
	}
}

func strMissing(s String) Nat {
	switch s { // ERROR "missing case \"\""
	case "a": 1
	}
}

// No cases on a type with constructors.
func noCasesNat(n Nat) Nat { switch n {} } // ERROR "missing case _"
