// errorcheck

package p

// §7.4: a proof term of the wrong type.
theorem WrongTerm(a, b Nat, h Eq[Nat, a](b)) Eq[Nat, b](a) {
	exact h // ERROR "type mismatch"
}

// §6.5: a func whose result is a proposition must be a theorem.
func proofFunc(n Nat) Eq[Nat, n](n) { // ERROR "use theorem"
	Eq.Refl[Nat, n]
}

// §6.6: a theorem's statement must be a proposition.
theorem NotProp(n Nat) Nat { // ERROR "not a proposition"
	exact n
}

// Until M7, a theorem's body is a lone exact or sorry.
theorem Tactic(n Nat) Eq[Nat, n](n) {
	rfl // ERROR "not supported yet \(M7\)"
}

theorem Later(n Nat) Eq[Nat, n](n) {
	sorry // WARNING "declaration uses sorry"
}

func undefined(n Nat) Nat {
	sorry // WARNING "declaration uses sorry"
}

func dupLevel[u, u Level]() Nat { Nat.Zero } // ERROR "duplicate level parameter u"

func badLevel() Sort(v) { Nat } // ERROR "undefined level: v"

func wrongResult() Nat { Prop } // ERROR "type mismatch"

// A failed declaration makes its users silent.
func useWrong() Nat { wrongResult() }

// §5.2: a level that nothing determines.
axiom Lift[u, v Level](A Sort(u)) Sort(v)

func lift() Nat {
	x := Lift(Nat) // ERROR "cannot determine universe level v of Lift"
	Nat.Zero
}

func liftExpected() Type { Lift(Nat) }

func liftGiven() Nat {
	x := Lift[v: 1](Nat)
	Nat.Zero
}
