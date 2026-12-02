package p

// The prelude's well-founded recursion (§6.9) needs no axioms.
#axioms NatLtWf
#axioms LexWf
#axioms InvImageWf
#axioms Nat.LtSuccSelf
#axioms Nat.LtSucc
#axioms Nat.LeTrans
#axioms Eq.Symm
#axioms Eq.Trans
#axioms CongrArg
#axioms Acc.Inv
#axioms Acc.FixEq
#axioms WellFounded.FixEq
#axioms CountSucc

#check WellFounded.Fix
#check Lex.Left
#check Lex.Right
#check Eq.Symm
#check Eq.Trans
#check CongrArg
#check WellFounded.FixEq

// Recursion through Fix, by hand: it computes.
func countF(x Nat, ih func(y Nat, h y < x) Nat) Nat {
	switch x {
	case Zero:    0
	case Succ(k): ih(k, k.LtSuccSelf()) + 1
	}
}

func count(n Nat) Nat {
	WellFounded.Fix[C: func(n Nat) { Nat }](NatLtWf(), countF, n)
}

// Its unfolding, from FixEq.
theorem CountSucc(k Nat) count(k + 1) == count(k) + 1 {
	exact NatLtWf().FixEq[C: func(n Nat) { Nat }](countF, k+1)
}

theorem CountUnfold(n Nat) count(n) == countF(n, func(y Nat, h y < n) { count(y) }) {
	exact NatLtWf().FixEq[C: func(n Nat) { Nat }](countF, n)
}

theorem CountTwo() count(2) == count(1) + 1 { exact CountSucc(1) }

func ackF(p Prod[Nat, Nat], ih func(q Prod[Nat, Nat], h Lex[Nat, Nat, Nat.Lt, Nat.Lt](q, p)) Nat) Nat {
	switch p {
	case {Zero, n}:          n + 1
	case {Succ(i), Zero}:    ih({i, 1}, Lex.Left(i, i+1, 1, 0, i.LtSuccSelf()))
	case {Succ(i), Succ(j)}: ih({i, ih({i + 1, j}, Lex.Right(i+1, j, j+1, j.LtSuccSelf()))}, Lex.Left(i, i+1, _, j+1, i.LtSuccSelf()))
	}
}

func ack(m, n Nat) Nat {
	WellFounded.Fix[C: func(p Prod[Nat, Nat]) { Nat }](LexWf(NatLtWf(), NatLtWf()), ackF, {m, n})
}

// Through an inverse image: the measure of a pair is its first component.
func countFst(p Prod[Nat, Nat]) Nat {
	WellFounded.Fix[C: func(p Prod[Nat, Nat]) { Nat }](
		InvImageWf(Nat.Lt, func(p Prod[Nat, Nat]) { p.fst }, NatLtWf()),
		func(x Prod[Nat, Nat], ih func(y Prod[Nat, Nat], h y.fst < x.fst) Nat) {
			switch x {
			case {Zero, b}:    b
			case {Succ(k), b}: ih({k, b + 1}, k.LtSuccSelf())
			}
		},
		p,
	)
}

// Bracket arguments of a method call.
func count2(n Nat) Nat {
	NatLtWf().Fix[C: func(n Nat) { Nat }](func(x Nat, ih func(y Nat, h y < x) Nat) { 7 }, n)
}

#eval count(10)
#eval count2(3)
#eval ack(2, 3)
#eval countFst({3, 4})

// Evaluation takes a step per level of the accessibility proof (§8.3).
func countDown(n Nat) Nat decreasing n {
	switch n {
	case Zero:    0
	case Succ(k): countDown(k) + 1
	}
}

#eval countDown(1000)
