package int

import "std/nat"

// Every integer is SubNatNat(a, b), a - b, for natural numbers a and b,
// and addition, negation, and multiplication act on such pairs as on
// the differences they stand for. The laws of Int follow from those of
// Nat.

// The parts of x: x == SubNatNat(x.pos(), x.neg()).
func (x Int) pos() Nat {
	switch x {
	case OfNat(p):   p
	case NegSucc(_): 0
	}
}

func (x Int) neg() Nat {
	switch x {
	case OfNat(_):   0
	case NegSucc(q): q + 1
	}
}

theorem (x Int) rep() x == SubNatNat(x.pos(), x.neg()) {
	cases x {
	case OfNat(p):
		unfold Int.pos, Int.neg, SubNatNat
		show Int.OfNat(p) == Nat.CasesOn(0-p, Int.OfNat(p), func(k Nat) { Int.NegSucc(k) })
		rewrite p.ZeroSub()
	case NegSucc(q): rfl
	}
}

// Adding k to both sides changes nothing.
theorem subAdd(a, b, k Nat) SubNatNat(a+k, b+k) == SubNatNat(a, b) {
	unfold SubNatNat
	rewrite b.addSubAdd(a, k), a.addSubAdd(b, k)
}

theorem posNeg(a, b Nat) SubNatNat(a, b).pos() + b == a + SubNatNat(a, b).neg() {
	exact switch a, b {
	case Zero, Zero:    Eq.Refl
	case Zero, Succ(q): Eq.Refl
	case Succ(p), Zero: proof {
			unfold SubNatNat
			rewrite (p + 1).ZeroSub()
		}
	case Succ(p), Succ(q): proof {
			rewrite subAdd(p, q, 1)
			show SubNatNat(p, q).pos() + q + 1 == p + 1 + SubNatNat(p, q).neg()
			rewrite posNeg(p, q), p.SuccAdd(SubNatNat(p, q).neg())
		}
	}
}

// Pairs that stand for the same difference give the same integer.
theorem subEq(a, b, c, d Nat, h a + d == c + b) SubNatNat(a, b) == SubNatNat(c, d) {
	calc {
		SubNatNat(a, b) == SubNatNat(a+d, b+d) : subAdd(a, b, d).Symm()
		_ == SubNatNat(c+b, b+d)               : proof { rewrite h }
		_ == SubNatNat(c+b, d+b)               : proof { rewrite b.AddComm(d) }
		_ == SubNatNat(c, d)                   : subAdd(c, d, b)
	}
}

theorem (x Int) addRep(y Int) x.Add(y) == SubNatNat(x.pos()+y.pos(), x.neg()+y.neg()) {
	cases x {
	case OfNat(p):
		cases y {
		case OfNat(r):
			show Int.OfNat(p + r) == SubNatNat(p+r, 0)
			exact Int.OfNat(p + r).rep()
		case NegSucc(q):
			show SubNatNat(p, q+1) == SubNatNat(p+0, 0+(q+1))
			rewrite (q + 1).ZeroAdd()
		}
	case NegSucc(m):
		cases y {
		case OfNat(n):
			show SubNatNat(n, m+1) == SubNatNat(0+n, m+1+0)
			rewrite n.ZeroAdd()
		case NegSucc(n):
			show Int.NegSucc(m + n + 1) == Int.NegSucc(m+1+n)
			rewrite m.SuccAdd(n)
		}
	}
}

theorem addSS(a, b, c, d Nat) SubNatNat(a, b).Add(SubNatNat(c, d)) == SubNatNat(a+c, b+d) {
	rewrite SubNatNat(a, b).addRep(SubNatNat(c, d))
	apply subEq
	// pa + pc + (b + d) == a + c + (na + nc), from pa + b == a + na and
	// pc + d == c + nc.
	rewrite SubNatNat(a, b).pos().addAddAdd(SubNatNat(c, d).pos(), b, d), posNeg(a, b), posNeg(c, d)
	rewrite a.addAddAdd(SubNatNat(a, b).neg(), c, SubNatNat(c, d).neg())
}
