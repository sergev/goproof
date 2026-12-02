package nat

// The instance of Decidable[q] that resolution finds.
func decision[q Prop, d Decidable[q]]() Decidable[q] { d }

// Bounded quantifiers: forall(m Nat) m < n -> q(m) is decidable when q is.
func DecForallLt(n Nat, q func(m Nat) Prop, d func(m Nat) Decidable[q(m)]) Decidable[forall(m Nat) m < n -> q(m)] {
	switch n {
	case Zero: Decidable.IsTrue(proof { intro m, h; exfalso; omega })
	case Succ(k):
		switch DecForallLt(k, q, d), d(k) {
		case IsTrue(h1), IsTrue(h2):
			Decidable.IsTrue(
				proof {
					intro m, hm
					cases m.LtOrGe(k) {
					case Inl(l): exact h1(m, l)
					case Inr(g):
						var e m == k = proof { omega }
						rewrite e
						exact h2
					}
				},
			)
		case IsFalse(n1), _: Decidable.IsFalse(proof { intro h; exact n1(func(m Nat, hm m < k) { h(m, proof { omega }) }) })
		case _, IsFalse(n2): Decidable.IsFalse(proof { intro h; exact n2(h(k, proof { omega })) })
		}
	}
}

// A bounded quantifier that fails has a witness.
theorem ExistsNotOfNotForallLt(n Nat, q func(m Nat) Prop, d func(m Nat) Decidable[q(m)], h !(forall(m Nat) m < n -> q(m))) exists(m Nat) m < n && !q(m) {
	induction n {
	case Zero:
		exfalso
		apply h
		intro m, hm
		exfalso
		omega
	case Succ(k, ih):
		cases d(k) {
		case IsFalse(nk): exact Exists.Intro(k, And.Mk(proof { omega }, nk))
		case IsTrue(qk):
			apply ExistsImp(_, ih(_))
			intro m, {lt, nq}
			exact And.Mk(proof { omega }, nq)
			intro all
			apply h
			intro m, hm
			cases m.LtOrGe(k) {
			case Inl(l): exact all(m, l)
			case Inr(g):
				var e m == k = proof { omega }
				rewrite e
				exact qk
			}
		}
	}
}

theorem ExistsImp[p, q func(m Nat) Prop](f forall(m Nat) p(m) -> q(m), h exists(m Nat) p(m)) exists(m Nat) q(m) {
	cases h {
	case Intro(m, hm): exact Exists.Intro(m, f(m, hm))
	}
}

// Primes: numbers from 2 whose only divisors are 1 and themselves.
func Prime(p Nat) Prop { 2 <= p && forall(m Nat) Dvd(m, p) -> m == 1 || m == p }

// The divisors to try: none between 2 and p.
theorem PrimeIff(p Nat) Prime(p) <-> 2 <= p && forall(m Nat) m < p -> m < 2 || !Dvd(m, p) {
	constructor
	intro {h2, hd}
	constructor
	exact h2
	intro m, hm
	cases decision[q: m < 2] {
	case IsTrue(l): left; exact l
	case IsFalse(l):
		right
		intro hdm
		cases hd(m, hdm) {
		case Inl(e): omega
		case Inr(e): omega
		}
	}
	intro {h2, hd}
	constructor
	exact h2
	intro m, hdm
	var le m <= p = DvdLe(hdm, proof { omega })
	cases m.LtOrGe(p) {
	case Inr(g): right; omega
	case Inl(l):
		cases hd(m, l) {
		case Inr(n): exfalso; exact n(hdm)
		case Inl(s):
			left
			cases NatDecEq[m, 0] {
			case IsTrue(z):
				exfalso
				rewrite z at hdm
				var pz p == 0 = ZeroDvd(hdm)
				omega
			case IsFalse(z): omega
			}
		}
	}
}

instance PrimeDecidable[p Nat] Decidable[Prime(p)] {
	DecOfIff[d: AndDec[dq: DecForallLt(p, func(m Nat) { m < 2 || !Dvd(m, p) }, func(m Nat) { decision[q: m < 2 || !Dvd(m, p)] })]](PrimeIff(p)),
}

theorem TwoPrime() Prime(2) { decide }

theorem (p Nat) TwoLe(h Prime(p)) 2 <= p { exact h.left }

theorem (p Nat) PrimePos(h Prime(p)) 0 < p {
	var t 2 <= p = h.left
	omega
}

// Every number from 2 has a prime divisor.
theorem ExistsPrimeDvd(n Nat, h 2 <= n) exists(p Nat) Prime(p) && Dvd(p, n) decreasing n {
	cases decision[q: Prime(n)] {
	case IsTrue(hp): exact Exists.Intro(n, And.Mk(hp, DvdRefl(n)))
	case IsFalse(hp):
		var q func(m Nat) Prop = func(m Nat) { m < 2 || !Dvd(m, n) }
		var nall !(forall(m Nat) m < n -> m < 2 || !Dvd(m, n)) = proof {
			intro all
			exact hp(PrimeIff(n).mpr(And.Mk(h, all)))
		}
		m, lt, nq := ExistsNotOfNotForallLt(n, q, func(m Nat) { decision[q: m < 2 || !Dvd(m, n)] }, nall)
		var hm2 2 <= m = proof {
			cases decision[q: m < 2] {
			case IsTrue(l):  exfalso; exact nq(Or.Inl(l))
			case IsFalse(l): omega
			}
		}
		var hdm Dvd(m, n) = proof {
			cases DvdDecidable[m, n] {
			case IsTrue(y):  exact y
			case IsFalse(y): exfalso; exact nq(Or.Inr(y))
			}
		}
		p, pp, pd := ExistsPrimeDvd(m, hm2)
		exact Exists.Intro(p, And.Mk(pp, DvdTrans(pd, hdm)))
	}
}

// The factorial.
func Factorial(n Nat) Nat {
	switch n {
	case Zero:    1
	case Succ(k): Factorial(k) * (k + 1)
	}
}

theorem FactorialPos(n Nat) 0 < Factorial(n) {
	induction n {
	case Zero: decide
	case Succ(k, ih):
		show 0 < Factorial(k) * (k+1)
		var le 1 * (k+1) <= Factorial(k) * (k+1) = (k + 1).MulLeMulRight(1, Factorial(k), ih)
		rewrite (k + 1).OneMul() at le
		omega
	}
}

theorem DvdFactorial(m, n Nat, h1 1 <= m, h2 m <= n) Dvd(m, Factorial(n)) {
	induction n {
	case Zero:
		exfalso
		omega
	case Succ(k, ih):
		show Dvd(m, Factorial(k)*(k+1))
		cases m.LtOrGe(k + 1) {
		case Inl(l): exact DvdMul(ih(proof { omega }), k+1)
		case Inr(g):
			var e m == k + 1 = proof { omega }
			rewrite e
			exact DvdMulLeft(k+1, Factorial(k))
		}
	}
}

// There are infinitely many primes: one at least n for every n.
theorem ExistsPrimeGe(n Nat) exists(p Nat) p >= n && Prime(p) {
	var pos 0 < Factorial(n) = FactorialPos(n)
	p, pp, pd := ExistsPrimeDvd(Factorial(n)+1, proof { omega })
	exists p
	constructor
	cases p.LtOrGe(n) {
	case Inr(g): exact g
	case Inl(l):
		exfalso
		var t 2 <= p = pp.left
		var df Dvd(p, Factorial(n)) = DvdFactorial(p, n, proof { omega }, proof { omega })
		var one p == 1 = DvdOne(DvdAddRight(df, pd))
		omega
	}
	exact pp
}
