package order

// Generic lemmas about preorders.
theorem LeOfEq[A Preorder](a, b A, h a == b) a <= b {
	rewrite h
	exact LeRefl(b)
}

theorem LeOfLt[A Preorder](a, b A, h a < b) a <= b { exact LtIffLeNotLe(a, b).mp(h).left }

theorem NotLeOfLt[A Preorder](a, b A, h a < b) !(b <= a) { exact LtIffLeNotLe(a, b).mp(h).right }

theorem LtOfLeOfNotLe[A Preorder](a, b A, h1 a <= b, h2 !(b <= a)) a < b { exact LtIffLeNotLe(a, b).mpr(And.Mk(h1, h2)) }

theorem LtIrrefl[A Preorder](a A) !(a < a) {
	intro h
	exact NotLeOfLt(a, a, h)(LeRefl(a))
}

theorem LtOfLtOfLe[A Preorder](a, b, c A, h1 a < b, h2 b <= c) a < c {
	apply LtOfLeOfNotLe(a, c, LeTrans(a, b, c, LeOfLt(a, b, h1), h2))
	intro h3
	exact NotLeOfLt(a, b, h1)(LeTrans(b, c, a, h2, h3))
}

theorem LtOfLeOfLt[A Preorder](a, b, c A, h1 a <= b, h2 b < c) a < c {
	apply LtOfLeOfNotLe(a, c, LeTrans(a, b, c, h1, LeOfLt(b, c, h2)))
	intro h3
	exact NotLeOfLt(b, c, h2)(LeTrans(c, a, b, h3, h1))
}

theorem LtTrans[A Preorder](a, b, c A, h1 a < b, h2 b < c) a < c { exact LtOfLtOfLe(a, b, c, h1, LeOfLt(b, c, h2)) }

theorem LtAsymm[A Preorder](a, b A, h a < b) !(b < a) {
	intro h2
	exact LtIrrefl(a)(LtTrans(a, b, a, h, h2))
}

// calc chains <=, <, and == on any preorder; == is the prelude's.
@priority(50)
instance LeLeTrans[A Preorder] Trans[A, func(a, b A) { a <= b }, func(a, b A) { a <= b }, func(a, b A) { a <= b }] {trans: LeTrans}

@priority(50)
instance LtLeTrans[A Preorder] Trans[A, func(a, b A) { a < b }, func(a, b A) { a <= b }, func(a, b A) { a < b }] {trans: LtOfLtOfLe}

@priority(50)
instance LeLtTrans[A Preorder] Trans[A, func(a, b A) { a <= b }, func(a, b A) { a < b }, func(a, b A) { a < b }] {trans: LtOfLeOfLt}

@priority(50)
instance LtLtTrans[A Preorder] Trans[A, func(a, b A) { a < b }, func(a, b A) { a < b }, func(a, b A) { a < b }] {trans: LtTrans}

// Partial orders.
theorem LeAntisymmIff[A PartialOrder](a, b A) a == b <-> a <= b && b <= a {
	constructor
	intro h; rewrite h; exact And.Mk(LeRefl(b), LeRefl(b))
	intro {h1, h2}; exact LeAntisymm(a, b, h1, h2)
}

theorem LtOfLeOfNe[A PartialOrder](a, b A, h1 a <= b, h2 a != b) a < b {
	apply LtOfLeOfNotLe(a, b, h1)
	intro h3
	exact h2(LeAntisymm(a, b, h1, h3))
}

// Linear orders: <= is decidable, and so is < through it.
@priority(50)
instance DecLeOfLinearOrder[A LinearOrder, a, b A] Decidable[a <= b] {DecLe(a, b)}

theorem LeIffLtOrEq[A LinearOrder](a, b A) a <= b <-> a < b || a == b {
	constructor
	intro h
	cases DecLe(b, a) {
	case IsTrue(hb):  right; exact LeAntisymm(a, b, h, hb)
	case IsFalse(hb): left; exact LtOfLeOfNotLe(a, b, h, hb)
	}
	intro h
	cases h {
	case Inl(l): exact LeOfLt(a, b, l)
	case Inr(e): exact LeOfEq(a, b, e)
	}
}

theorem LtOfNotLe[A LinearOrder](a, b A, h !(a <= b)) b < a {
	cases LeTotal(a, b) {
	case Inl(l): exfalso; exact h(l)
	case Inr(r): exact LtOfLeOfNotLe(b, a, r, h)
	}
}

theorem NotLeIff[A LinearOrder](a, b A) !(a <= b) <-> b < a {
	constructor
	intro h; exact LtOfNotLe(a, b, h)
	intro h; exact NotLeOfLt(b, a, h)
}

theorem NotLtIff[A LinearOrder](a, b A) !(a < b) <-> b <= a {
	constructor
	intro h
	cases DecLe(b, a) {
	case IsTrue(hb):  exact hb
	case IsFalse(hb): exfalso; exact h(LtOfNotLe(b, a, hb))
	}
	intro h, h2
	exact NotLeOfLt(a, b, h2)(h)
}

theorem LtTrichotomy[A LinearOrder](a, b A) a < b || a == b || b < a {
	cases DecLe(a, b) {
	case IsTrue(h):
		cases LeIffLtOrEq(a, b).mp(h) {
		case Inl(l): left; exact l
		case Inr(e): right; left; exact e
		}
	case IsFalse(h): right; right; exact LtOfNotLe(a, b, h)
	}
}

// The smaller and the larger of two values.
func Min[A LinearOrder](a, b A) A { if a <= b { a } else { b } }

func Max[A LinearOrder](a, b A) A { if a <= b { b } else { a } }

theorem MinEqLeft[A LinearOrder](a, b A, h a <= b) Min(a, b) == a {
	unfold Min
	rewrite IfPos(_, a, b, h)
}

theorem MinEqRight[A LinearOrder](a, b A, h b <= a) Min(a, b) == b {
	unfold Min
	cases DecLe(a, b) {
	case IsTrue(h2):  rewrite IfPos(_, a, b, h2); exact LeAntisymm(a, b, h2, h)
	case IsFalse(h2): rewrite IfNeg(_, a, b, h2)
	}
}

theorem MaxEqRight[A LinearOrder](a, b A, h a <= b) Max(a, b) == b {
	unfold Max
	rewrite IfPos(_, b, a, h)
}

theorem MaxEqLeft[A LinearOrder](a, b A, h b <= a) Max(a, b) == a {
	unfold Max
	cases DecLe(a, b) {
	case IsTrue(h2):  rewrite IfPos(_, b, a, h2); exact LeAntisymm(b, a, h, h2)
	case IsFalse(h2): rewrite IfNeg(_, b, a, h2)
	}
}

theorem MinLeLeft[A LinearOrder](a, b A) Min(a, b) <= a {
	cases LeTotal(a, b) {
	case Inl(h): rewrite MinEqLeft(a, b, h); exact LeRefl(a)
	case Inr(h): rewrite MinEqRight(a, b, h); exact h
	}
}

theorem MinLeRight[A LinearOrder](a, b A) Min(a, b) <= b {
	cases LeTotal(a, b) {
	case Inl(h): rewrite MinEqLeft(a, b, h); exact h
	case Inr(h): rewrite MinEqRight(a, b, h); exact LeRefl(b)
	}
}

theorem LeMin[A LinearOrder](a, b, c A, h1 c <= a, h2 c <= b) c <= Min(a, b) {
	cases LeTotal(a, b) {
	case Inl(h): rewrite MinEqLeft(a, b, h); exact h1
	case Inr(h): rewrite MinEqRight(a, b, h); exact h2
	}
}

theorem LeMaxLeft[A LinearOrder](a, b A) a <= Max(a, b) {
	cases LeTotal(a, b) {
	case Inl(h): rewrite MaxEqRight(a, b, h); exact h
	case Inr(h): rewrite MaxEqLeft(a, b, h); exact LeRefl(a)
	}
}

theorem LeMaxRight[A LinearOrder](a, b A) b <= Max(a, b) {
	cases LeTotal(a, b) {
	case Inl(h): rewrite MaxEqRight(a, b, h); exact LeRefl(b)
	case Inr(h): rewrite MaxEqLeft(a, b, h); exact h
	}
}

theorem MaxLe[A LinearOrder](a, b, c A, h1 a <= c, h2 b <= c) Max(a, b) <= c {
	cases LeTotal(a, b) {
	case Inl(h): rewrite MaxEqRight(a, b, h); exact h2
	case Inr(h): rewrite MaxEqLeft(a, b, h); exact h1
	}
}

theorem MinComm[A LinearOrder](a, b A) Min(a, b) == Min(b, a) {
	exact LeAntisymm(_, _, LeMin(b, a, _, MinLeRight(a, b), MinLeLeft(a, b)), LeMin(a, b, _, MinLeRight(b, a), MinLeLeft(b, a)))
}

theorem MaxComm[A LinearOrder](a, b A) Max(a, b) == Max(b, a) {
	exact LeAntisymm(_, _, MaxLe(a, b, _, LeMaxRight(b, a), LeMaxLeft(b, a)), MaxLe(b, a, _, LeMaxRight(a, b), LeMaxLeft(a, b)))
}

@simp
theorem MinSelf[A LinearOrder](a A) Min(a, a) == a { exact MinEqLeft(a, a, LeRefl(a)) }

@simp
theorem MaxSelf[A LinearOrder](a A) Max(a, a) == a { exact MaxEqLeft(a, a, LeRefl(a)) }
