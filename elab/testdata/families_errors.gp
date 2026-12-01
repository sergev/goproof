// errorcheck

package p

type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

func head[A Type, n Nat](v Vec[A](n + 1), d A) A {
	switch v {
	case Nil:        d // ERROR "case can never match"
	case Cons(x, _): x
	}
}

func none[A Type, n Nat](v Vec[A](n + 1)) A {
	switch v { // ERROR "missing case Cons\(_, _\)"
	}
}

// The result depends on v, whose indices are not variables.
theorem Dep[A Type, n Nat](v Vec[A](n + 1)) v == v {
	exact switch v {
	case Cons(x, _): Eq.Refl // ERROR "the result depends on it"
	}
}

// §8.4: a proof of a disjunction cannot produce data.
type Or2[a, b Prop] inductive Prop {
	L(h a)
	R(h b)
}

func side(h Or2[True, True]) Bool {
	switch h {
	case L(_): true // ERROR "Prop"
	case R(_): false
	}
}
