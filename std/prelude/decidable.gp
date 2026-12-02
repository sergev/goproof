package prelude

// Decisions, and the targets of if (spec §5.11, §8.5).

var [u Level]

// if c { t } else { e }.
func Ite[A Sort(u)](c Prop, h Decidable[c], t, e A) A {
	switch h {
	case IsFalse(_): e
	case IsTrue(_):  t
	}
}

// if h := c { t(h) } else { e(h) }.
func Dite[A Sort(u)](c Prop, h Decidable[c], t func(h c) A, e func(h Not(c)) A) A {
	switch h {
	case IsFalse(n): e(n)
	case IsTrue(y):  t(y)
	}
}

// decide(p) is the decision of p as a Bool (spec §5.7).
func decide[p Prop](h Decidable[p]) Bool {
	switch h {
	case IsFalse(_): false
	case IsTrue(_):  true
	}
}

// The proof of the tactic decide (spec §7.8): a decision that evaluates
// to true.
theorem OfDecideEqTrue[p Prop](h Decidable[p]) decide[p](h) == true -> p {
	exact switch h {
	case IsFalse(_): func(e Bool.false == true) { False.Rec[motive: func(_ False) { p }](FalseNeTrue(e)) }
	case IsTrue(y):  func(_ Bool.true == true) { y }
	}
}

// A decision that evaluates to false refutes its proposition.
theorem OfDecideEqFalse[p Prop](h Decidable[p]) decide[p](h) == false -> !p {
	exact switch h {
	case IsFalse(n): func(_ Bool.false == false) { n }
	case IsTrue(_):  func(e Bool.true == false) { False.Rec[motive: func(_ False) { !p }](FalseNeTrue(e.Symm())) }
	}
}

// A decision from a Bool b that reflects p.
func DecOfBool[p Prop](b Bool) func(t b == true -> p, f b == false -> Not(p)) Decidable[p] {
	switch b {
	case false: func(t Bool.false == true -> p, f Bool.false == false -> Not(p)) { Decidable.IsFalse(f(Eq.Refl)) }
	case true:  func(t Bool.true == true -> p, f Bool.true == false -> Not(p)) { Decidable.IsTrue(t(Eq.Refl)) }
	}
}

theorem FalseNeTrue(h Bool.false == true) False { exact Bool.NoConfusion(h) }

// A Bool condition b, as b == true. It decides the order of Nat too.
instance BoolDec[b Bool] Decidable[b == true] {
	DecOfBool(b)(func(h b == true) { h }, func(h b == false, e b == true) { FalseNeTrue(h.Symm().Trans(e)) }),
}

// Nat.Beq decides n == m.
theorem (n Nat) BeqRefl() Nat.Beq(n, n) == true {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): exact ih
	}
}

theorem (n Nat) EqOfBeq(m Nat, h Nat.Beq(n, m) == true) n == m {
	exact switch n, m {
	case Zero, Zero:       Eq.Refl
	case Zero, Succ(_):    Bool.NoConfusion(h)
	case Succ(_), Zero:    Bool.NoConfusion(h)
	case Succ(a), Succ(b): a.CongrSucc(b, a.EqOfBeq(b, h))
	}
}

theorem (n Nat) BeqOfEq(m Nat, h n == m) Nat.Beq(n, m) == true {
	rewrite h
	exact m.BeqRefl()
}

theorem (n Nat) NeOfBeqFalse(m Nat, h Nat.Beq(n, m) == false) n != m {
	intro e
	rewrite n.BeqOfEq(m, e) at h
	contradiction
}

instance NatDecEq[n, m Nat] Decidable[n == m] {
	DecOfBool(Nat.Beq(n, m))(n.EqOfBeq(m), n.NeOfBeqFalse(m)),
}

// The integers.
theorem NotNonNegNegSucc(n Nat, h NonNeg(Int.NegSucc(n))) False {
	cases h
}

func DecNonNeg(a Int) Decidable[NonNeg(a)] {
	switch a {
	case OfNat(n):   Decidable.IsTrue(NonNeg.Mk(n))
	case NegSucc(n): Decidable.IsFalse(NotNonNegNegSucc(n))
	}
}

instance IntDecLe[a, b Int] Decidable[a <= b] {DecNonNeg(b.Sub(a))}

instance IntDecLt[a, b Int] Decidable[a < b] {DecNonNeg(b.Sub(a.Add(Int.OfNat(1))))}

theorem OfNatInj(m, n Nat, h Int.OfNat(m) == Int.OfNat(n)) m == n {
	exact Int.NoConfusion(h, func(e m == n) { e })
}

theorem NegSuccInj(m, n Nat, h Int.NegSucc(m) == Int.NegSucc(n)) m == n {
	exact Int.NoConfusion(h, func(e m == n) { e })
}

func DecEqInt(a, b Int) Decidable[a == b] {
	switch a, b {
	case OfNat(m), OfNat(n):
		DecOfBool(Nat.Beq(m, n))(
			func(h Nat.Beq(m, n) == true) { CongrArg(Int.OfNat, m.EqOfBeq(n, h)) },
			func(h Nat.Beq(m, n) == false, e Int.OfNat(m) == Int.OfNat(n)) { m.NeOfBeqFalse(n, h)(OfNatInj(m, n, e)) },
		)
	case NegSucc(m), NegSucc(n):
		DecOfBool(Nat.Beq(m, n))(
			func(h Nat.Beq(m, n) == true) { CongrArg(Int.NegSucc, m.EqOfBeq(n, h)) },
			func(h Nat.Beq(m, n) == false, e Int.NegSucc(m) == Int.NegSucc(n)) { m.NeOfBeqFalse(n, h)(NegSuccInj(m, n, e)) },
		)
	case OfNat(m), NegSucc(n):
		Decidable.IsFalse(func(e Int.OfNat(m) == Int.NegSucc(n)) { Int.NoConfusion(e) })
	case NegSucc(m), OfNat(n):
		Decidable.IsFalse(func(e Int.NegSucc(m) == Int.OfNat(n)) { Int.NoConfusion(e) })
	}
}

instance IntDecEq[a, b Int] Decidable[a == b] {DecEqInt(a, b)}

// The connectives.
instance TrueDec Decidable[True] {Decidable.IsTrue(True.Intro)}

instance FalseDec Decidable[False] {Decidable.IsFalse(func(h False) { h })}

instance NotDec[p Prop, d Decidable[p]] Decidable[!p] {
	switch d {
	case IsFalse(n): Decidable.IsTrue(n)
	case IsTrue(y):  Decidable.IsFalse(func(n Not(p)) { n(y) })
	},
}

instance AndDec[p, q Prop, dp Decidable[p], dq Decidable[q]] Decidable[p && q] {
	switch dp, dq {
	case IsFalse(n), _:         Decidable.IsFalse(func(h p && q) { n(h.left) })
	case IsTrue(_), IsFalse(n): Decidable.IsFalse(func(h p && q) { n(h.right) })
	case IsTrue(a), IsTrue(b):  Decidable.IsTrue(And.Mk(a, b))
	},
}

instance OrDec[p, q Prop, dp Decidable[p], dq Decidable[q]] Decidable[p || q] {
	switch dp, dq {
	case IsTrue(a), _:           Decidable.IsTrue(Or.Inl(a))
	case IsFalse(_), IsTrue(b):  Decidable.IsTrue(Or.Inr(b))
	case IsFalse(n), IsFalse(m): Decidable.IsFalse(func(h p || q) { Or.Rec[motive: func(_ p || q) { False }](n, m, h) })
	},
}

instance IffDec[p, q Prop, dp Decidable[p], dq Decidable[q]] Decidable[p <-> q] {
	switch dp, dq {
	case IsTrue(a), IsTrue(b):   Decidable.IsTrue(Iff.Mk(func(_ p) { b }, func(_ q) { a }))
	case IsFalse(n), IsFalse(m): Decidable.IsTrue(Iff.Mk(func(x p) { False.Rec[motive: func(_ False) { q }](n(x)) }, func(y q) { False.Rec[motive: func(_ False) { p }](m(y)) }))
	case IsTrue(a), IsFalse(m):  Decidable.IsFalse(func(h p <-> q) { m(h.mp(a)) })
	case IsFalse(n), IsTrue(b):  Decidable.IsFalse(func(h p <-> q) { n(h.mpr(b)) })
	},
}
