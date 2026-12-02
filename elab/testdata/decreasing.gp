package p

// Well-founded recursion with decreasing clauses (§6.9).

func half(n Nat) Nat decreasing n {
	switch n {
	case 0:     0
	case 1:     0
	case k + 2: half(k) + 1
	}
}

// A lexicographic measure. It is parenthesized because the measure is a
// header context.
func ack(m, n Nat) Nat decreasing ({m, n}) {
	switch m, n {
	case Zero, _:          n + 1
	case Succ(i), Zero:    ack(i, 1)
	case Succ(i), Succ(j): ack(i, ack(Succ(i), j))
	}
}

// The measure is a hypothesis's subject: the default prover uses h, as
// the switch has refined it to k + 1 < n.
func down(n, m Nat, h m < n) Nat decreasing n {
	switch m {
	case Zero:    n
	case Succ(k): down(k+1, k, k.LtSuccSelf())
	}
}

// An explicit proof of the obligations: here 0 < k + 1, which computes.
func toZero(n Nat) Nat decreasing n proof { exact Eq.Refl } {
	switch n {
	case Zero:    0
	case Succ(k): toZero(0) + 1
	}
}

// A theorem by well-founded recursion.
theorem LeSelf(n Nat) n <= n decreasing n {
	exact switch n {
	case Zero:    Eq.Refl
	case Succ(k): LeSelf(k)
	}
}

// Mutual recursion: every member has a decreasing clause.
func isEven(n Nat) Bool decreasing n {
	switch n {
	case Zero:    true
	case Succ(k): isOdd(k)
	}
}

func isOdd(n Nat) Bool decreasing n {
	switch n {
	case Zero:    false
	case Succ(k): isEven(k)
	}
}

// Three members with different parameters.
func a(n Nat) Nat decreasing n {
	switch n {
	case Zero:    0
	case Succ(k): b(k, 1) + 1
	}
}

func b(n, m Nat) Nat decreasing n {
	switch n {
	case Zero:    m
	case Succ(k): c(k) + m
	}
}

func c(n Nat) Nat decreasing n {
	switch n {
	case Zero:    0
	case Succ(k): a(k) * 2
	}
}

#eval half(10)
#eval ack(2, 3)
#eval down(5, 3, Eq.Refl)
#eval toZero(9)
#eval isEven(10)
#eval isOdd(10)
#eval a(5)

// Equations (§8.6), proved from WellFounded.FixEq.
#check half.Eq1
#check half.Eq3
#check ack.Eq1
#check ack.Eq2
#check ack.Eq3
#check isEven.Eq2
#check isOdd.Eq2
#check b.Eq2
#check down.Eq2
#axioms ack.Eq3

theorem HalfStep(k Nat) half(k + 2) == half(k) + 1 { exact half.Eq3 }

theorem AckStep(i, j Nat) ack(i+1, j+1) == ack(i, ack(i+1, j)) { exact ack.Eq3 }

// Unfolding equations (§8.6).
#check half.Unfold
#check ack.Unfold
#check down.Unfold
#check toZero.Unfold
#check isEven.Unfold
#check isOdd.Unfold
#check a.Unfold
#check b.Unfold
#check c.Unfold
#axioms ack.Unfold

theorem HalfOne() half(1) == 0 { exact half.Unfold(1) }

// A measure of a type with a WellFoundedRelation instance (§6.9).
type Fuel struct {
	n Nat
}

instance FuelWf WellFoundedRelation[Fuel] {
	rel: InvImage(Nat.Lt, func(f Fuel) { f.n }),
	wf:  InvImageWf(Nat.Lt, func(f Fuel) { f.n }, NatLtWf),
}

func burn(f Fuel) Nat decreasing f proof { exact Nat.LtSuccSelf(_) } {
	switch f {
	case Mk(Zero):    0
	case Mk(Succ(k)): burn(Fuel{k}) + 1
	}
}

#eval burn(Fuel{5})

// The default proof of an obligation uses omega, and ModLt for a
// remainder by a variable (§6.9).
func gcd(a, b Nat) Nat decreasing b {
	if h := b == 0 { a } else { gcd(b, a%b) }
}

func log2(n Nat) Nat decreasing n {
	if h := n < 2 { 0 } else { log2(n / 2) + 1 }
}

#eval gcd(12, 18)
#eval log2(1000)

// unfold takes one step, though the unfolding exposes more calls.
theorem gcdZero(a Nat) gcd(a, 0) == a {
	unfold gcd
	rfl
}
