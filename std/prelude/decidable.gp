package prelude

// Decisions, and the targets of if (spec §5.11, §8.5).

var [u, v Level]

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

// The branches of if, when the condition is known (spec §7.8): simp
// proves the condition from the hypotheses in scope.

@simp
theorem IfPos[A Sort(u), c Prop](h Decidable[c], t, e A, hc c) Ite(c, h, t, e) == t {
	cases h {
	case IsFalse(hn): exact switch hn(hc) {}
	case IsTrue(_):   rfl
	}
}

@simp
theorem IfNeg[A Sort(u), c Prop](h Decidable[c], t, e A, hn Not(c)) Ite(c, h, t, e) == e {
	cases h {
	case IsFalse(_): rfl
	case IsTrue(hc): exact switch hn(hc) {}
	}
}

// A property of an if, from both branches.
theorem IteCases[A Sort(u), c Prop](P func(A) Prop, h Decidable[c], t, e A, ht c -> P(t), he Not(c) -> P(e)) P(Ite(c, h, t, e)) {
	cases h {
	case IsFalse(n): exact he(n)
	case IsTrue(y):  exact ht(y)
	}
}

@simp
theorem IteSame[A Sort(u), c Prop](h Decidable[c], t A) Ite(c, h, t, t) == t {
	cases h
	all { rfl }
}

@simp
theorem DitePos[A Sort(u), c Prop](h Decidable[c], t func(h c) A, e func(h Not(c)) A, hc c) Dite(c, h, t, e) == t(hc) {
	cases h {
	case IsFalse(hn): exact switch hn(hc) {}
	case IsTrue(_):   rfl
	}
}

@simp
theorem DiteNeg[A Sort(u), c Prop](h Decidable[c], t func(h c) A, e func(h Not(c)) A, hn Not(c)) Dite(c, h, t, e) == e(hn) {
	cases h {
	case IsFalse(_): rfl
	case IsTrue(hc): exact switch hn(hc) {}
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

// Types whose equality is decidable. A structure has an instance when its
// fields do (spec §6.7.3).
type DecidableEq[A Type(u)] interface {
	decEq(a, b A) Decidable[a == b]
}

instance DecEqDec[A Type(u), d DecidableEq[A], a, b A] Decidable[a == b] {DecidableEq.decEq(a, b)}

// A decision of q decides an equivalent p.
func DecOfIff[p, q Prop, d Decidable[q]](h p <-> q) Decidable[p] {
	switch d {
	case IsFalse(n): Decidable.IsFalse(func(x p) { n(h.mp(x)) })
	case IsTrue(y):  Decidable.IsTrue(h.mpr(y))
	}
}

instance NatDecidableEq DecidableEq[Nat] {decEq: func(a, b Nat) Decidable[a == b] { NatDecEq[a, b] }}

instance IntDecidableEq DecidableEq[Int] {decEq: DecEqInt}

func DecEqBool(a, b Bool) Decidable[a == b] {
	switch a, b {
	case false, false: Decidable.IsTrue(Eq.Refl)
	case true, true:   Decidable.IsTrue(Eq.Refl)
	case false, true:  Decidable.IsFalse(func(e Bool.false == Bool.true) { FalseNeTrue(e) })
	case true, false:  Decidable.IsFalse(func(e Bool.true == Bool.false) { FalseNeTrue(e.Symm()) })
	}
}

instance BoolDecidableEq DecidableEq[Bool] {decEq: DecEqBool}

func DecEqChar(a, b Char) Decidable[a == b] {
	switch a, b {
	case OfNat(m), OfNat(n):
		DecOfIff[d: NatDecEq[m, n]](
			Iff.Mk(
				func(e Char.OfNat(m) == Char.OfNat(n)) { Char.NoConfusion(e, func(h m == n) { h }) },
				func(e m == n) { CongrArg(Char.OfNat, e) },
			),
		)
	}
}

instance CharDecidableEq DecidableEq[Char] {decEq: DecEqChar}

theorem ConsIff[A Type(u)](x, y A, s, t List[A]) List.Cons(x, s) == List.Cons(y, t) <-> x == y && s == t {
	exact Iff.Mk(
		func(e List.Cons(x, s) == List.Cons(y, t)) { List.NoConfusion(e, func(h1 x == y, h2 s == t) { And.Mk(h1, h2) }) },
		func(h x == y && s == t) { CongrArg(func(z A) { List.Cons(z, s) }, h.left).Trans(CongrArg(func(r List[A]) { List.Cons(y, r) }, h.right)) },
	)
}

func DecEqList[A Type(u), d DecidableEq[A]](xs, ys List[A]) Decidable[xs == ys] {
	switch xs, ys {
	case Nil, Nil:               Decidable.IsTrue(Eq.Refl)
	case Nil, Cons(x, s):        Decidable.IsFalse(func(e List.Nil == List.Cons(x, s)) { List.NoConfusion(e) })
	case Cons(x, s), Nil:        Decidable.IsFalse(func(e List.Cons(x, s) == List.Nil) { List.NoConfusion(e) })
	case Cons(x, s), Cons(y, t): DecOfIff[d: AndDec[dp: DecidableEq.decEq(x, y), dq: DecEqList(s, t)]](ConsIff(x, y, s, t))
	}
}

instance ListDecidableEq[A Type(u), d DecidableEq[A]] DecidableEq[List[A]] {decEq: DecEqList}

func DecEqString(a, b String) Decidable[a == b] {
	switch a, b {
	case Mk(s), Mk(t):
		DecOfIff[d: DecEqList(s, t)](
			Iff.Mk(
				func(e String.Mk(s) == String.Mk(t)) { String.NoConfusion(e, func(h s == t) { h }) },
				func(h s == t) { CongrArg(String.Mk, h) },
			),
		)
	}
}

instance StringDecidableEq DecidableEq[String] {decEq: DecEqString}

func DecEqProd[A Type(u), B Type(v), dA DecidableEq[A], dB DecidableEq[B]](a, b Prod[A, B]) Decidable[a == b] {
	switch a, b {
	case Mk(x, y), Mk(x2, y2):
		DecOfIff[d: AndDec[dp: DecidableEq.decEq(x, x2), dq: DecidableEq.decEq(y, y2)]](
			Iff.Mk(
				func(e Prod.Mk(x, y) == Prod.Mk(x2, y2)) { Prod.NoConfusion(e, func(h1 x == x2, h2 y == y2) { And.Mk(h1, h2) }) },
				func(h x == x2 && y == y2) { CongrArg(func(z A) { Prod.Mk(z, y) }, h.left).Trans(CongrArg(func(z B) { Prod.Mk(x2, z) }, h.right)) },
			),
		)
	}
}

instance ProdDecidableEq[A Type(u), B Type(v), dA DecidableEq[A], dB DecidableEq[B]] DecidableEq[Prod[A, B]] {decEq: DecEqProd}
