package p

// Recursion on proofs of inductive predicates (§6.9).

type Even inductive(n Nat) Prop {
	Zero            : Even(0)
	Step(h Even(n)) : Even(n + 2)
}

var [n, m Nat]

func isEven(k Nat) Bool {
	switch k {
	case 0:     true
	case 1:     false
	case j + 2: isEven(j)
	}
}

theorem EvenIsEven(h Even(n)) isEven(n) == true {
	exact switch h {
	case Zero:     Eq.Refl
	case Step(h'): EvenIsEven(h')
	}
}

func add(a, b Nat) Nat {
	switch b {
	case Zero:    a
	case Succ(k): Nat.Succ(add(a, k))
	}
}

// Another parameter varies from call to call.
theorem EvenAdd(h Even(n), g Even(m)) Even(add(m, n)) {
	exact switch h {
	case Zero:     g
	case Step(h'): Even.Step(EvenAdd(h', g))
	}
}

// Mutual recursion on two predicates.
type Ev inductive(n Nat) Prop {
	Zero          : Ev(0)
	Succ(h Od(n)) : Ev(n + 1)
}

type Od inductive(n Nat) Prop {
	Succ(h Ev(n)) : Od(n + 1)
}

theorem EvIsEven(h Ev(n)) isEven(n) == true {
	exact switch h {
	case Zero:    Eq.Refl
	case Succ(o): OdIsOdd2(o)
	}
}

theorem OdIsOdd(h Od(n)) isEven(n) == false {
	exact switch h {
	case Succ(e): EvIsEven2(e)
	}
}

theorem EvIsEven2(h Ev(n)) isEven(n + 1) == false {
	exact switch h {
	case Zero:    Eq.Refl
	case Succ(o): OdIsOdd(o)
	}
}

theorem OdIsOdd2(h Od(n)) isEven(n + 1) == true {
	exact switch h {
	case Succ(e): EvIsEven(e)
	}
}

#axioms EvenAdd
#axioms OdIsOdd
