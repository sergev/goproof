package prelude

// The reflection behind ring (spec §7.8). The tactic reads both sides of
// an equation as RingExprs over atoms, whose Denote is the user's
// expression definitionally. Norm puts an expression in a normal form, a
// sorted list of monomials with natural coefficients; CheckSound proves
// that expressions with the same normal form are equal, in every
// commutative semiring. In a commutative ring, an expression is read as a
// difference of two such forms, P - N, and a == b is checked as
// P(a) + N(b) == P(b) + N(a).

// Laws that follow from those of CommSemiring.
theorem AddZero[R CommSemiring](a R) a + 0 == a {
	rewrite AddComm(a, 0)
	exact ZeroAdd(a)
}

theorem MulOne[R CommSemiring](a R) a * 1 == a {
	rewrite MulComm(a, 1)
	exact OneMul(a)
}

theorem MulZero[R CommSemiring](a R) a * 0 == 0 {
	rewrite MulComm(a, 0)
	exact ZeroMul(a)
}

theorem AddMul[R CommSemiring](a, b, c R) (a + b)*c == a*c + b*c {
	rewrite MulComm(a+b, c), LeftDistrib(c, a, b), MulComm(c, a), MulComm(c, b)
}

theorem AddLeftComm[R CommSemiring](a, b, c R) a + (b+c) == b + (a+c) {
	rewrite <-AddAssoc(a, b, c), AddComm(a, b), AddAssoc(b, a, c)
}

theorem MulLeftComm[R CommSemiring](a, b, c R) a * (b*c) == b * (a*c) {
	rewrite <-MulAssoc(a, b, c), MulComm(a, b), MulAssoc(b, a, c)
}

// Numerals add and multiply as natural numbers do.
theorem OfNatAdd[R CommSemiring](m, n Nat) R(OfNat.ofNat(m + n)) == R(OfNat.ofNat(m)) + R(OfNat.ofNat(n)) {
	induction n {
	case Zero: exact AddZero(R(OfNat.ofNat(m))).Symm()
	case Succ(k, ih):
		show R(OfNat.ofNat(m + k + 1)) == R(OfNat.ofNat(m)) + R(OfNat.ofNat(k+1))
		rewrite OfNatSucc[R: R](m + k), OfNatSucc[R: R](k), ih
		exact AddAssoc(R(OfNat.ofNat(m)), OfNat.ofNat(k), 1)
	}
}

theorem OfNatMul[R CommSemiring](m, n Nat) R(OfNat.ofNat(m * n)) == R(OfNat.ofNat(m)) * R(OfNat.ofNat(n)) {
	induction n {
	case Zero: exact MulZero(R(OfNat.ofNat(m))).Symm()
	case Succ(k, ih):
		show R(OfNat.ofNat(m*k + m)) == R(OfNat.ofNat(m)) * R(OfNat.ofNat(k+1))
		rewrite OfNatAdd[R: R](m*k, m), ih, OfNatSucc[R: R](k), LeftDistrib(R(OfNat.ofNat(m)), OfNat.ofNat(k), 1), MulOne(R(OfNat.ofNat(m)))
	}
}

// Expressions over atoms, as ring reads them.
type RingExpr inductive {
	Atom(i Nat)
	Num(n Nat)
	Add(a, b RingExpr)
	Mul(a, b RingExpr)
	Pow(a RingExpr, n Nat)
	Neg(a RingExpr)
	Sub(a, b RingExpr)
}

// RingAtom is the atom i of xs.
func RingAtom[R CommSemiring](xs List[R], i Nat) R {
	switch xs, i {
	case Nil, _:              0
	case Cons(x, _), Zero:    x
	case Cons(_, r), Succ(k): RingAtom(r, k)
	}
}

// A monomial: a coefficient and a product of atoms, by their indices, in
// order.
type Mono struct {
	c  Nat
	vs List[Nat]
}

func VarsProd[R CommSemiring](vs List[Nat], xs List[R]) R {
	switch vs {
	case Nil:        1
	case Cons(i, r): RingAtom(xs, i) * VarsProd(r, xs)
	}
}

func MonoD[R CommSemiring](m Mono, xs List[R]) R { R(OfNat.ofNat(m.c)) * VarsProd(m.vs, xs) }

// A polynomial: a sum of monomials, in the order of VarsLt.
func PolyD[R CommSemiring](p List[Mono], xs List[R]) R {
	switch p {
	case Nil:        0
	case Cons(m, r): MonoD(m, xs) + PolyD(r, xs)
	}
}

func InsertVar(i Nat, vs List[Nat]) List[Nat] {
	switch vs {
	case Nil: {i}
	case Cons(j, r):
		if Nat.Ble(i, j) {
			List.Cons(i, List.Cons(j, r))
		} else {
			List.Cons(j, InsertVar(i, r))
		}
	}
}

func MulVars(as, bs List[Nat]) List[Nat] {
	switch as {
	case Nil:        bs
	case Cons(i, r): InsertVar(i, MulVars(r, bs))
	}
}

theorem InsertVarProd[R CommSemiring](i Nat, vs List[Nat], xs List[R]) VarsProd(InsertVar(i, vs), xs) == RingAtom(xs, i) * VarsProd(vs, xs) {
	induction vs {
	case Nil: rfl
	case Cons(j, r, ih):
		if h := i <= j {
			simp only InsertVar, IfPos, h
		} else {
			simp only InsertVar, IfNeg, h
			show RingAtom(xs, j) * VarsProd(InsertVar(i, r), xs) == RingAtom(xs, i) * (RingAtom(xs, j)*VarsProd(r, xs))
			rewrite ih
			exact MulLeftComm(RingAtom(xs, j), RingAtom(xs, i), VarsProd(r, xs))
		}
	}
}

theorem MulVarsProd[R CommSemiring](as, bs List[Nat], xs List[R]) VarsProd(MulVars(as, bs), xs) == VarsProd(as, xs) * VarsProd(bs, xs) {
	induction as {
	case Nil: exact OneMul(VarsProd(bs, xs)).Symm()
	case Cons(i, r, ih):
		show VarsProd(InsertVar(i, MulVars(r, bs)), xs) == RingAtom(xs, i) * VarsProd(r, xs) * VarsProd(bs, xs)
		rewrite InsertVarProd(i, MulVars(r, bs), xs), ih
		exact MulAssoc(RingAtom(xs, i), VarsProd(r, xs), VarsProd(bs, xs)).Symm()
	}
}

theorem MulMulComm[R CommSemiring](a, b, c, d R) a * b * (c*d) == a * c * (b*d) {
	rewrite MulAssoc(a, b, c*d), MulLeftComm(b, c, d), <-MulAssoc(a, c, b*d)
}

// The order of monomials: lexicographic on their atoms. The comparisons
// are Boolean functions of the kernel, which it computes on literals.
func VarsLt(as, bs List[Nat]) Bool {
	switch as, bs {
	case Nil, Nil:        false
	case Nil, Cons(_, _): true
	case Cons(_, _), Nil: false
	case Cons(a, ar), Cons(b, br):
		if Nat.Beq(a, b) {
			VarsLt(ar, br)
		} else {
			Nat.Ble(a, b)
		}
	}
}

func VarsEq(as, bs List[Nat]) Bool {
	switch as, bs {
	case Nil, Nil:                 true
	case Nil, Cons(_, _):          false
	case Cons(_, _), Nil:          false
	case Cons(a, ar), Cons(b, br): and(Nat.Beq(a, b), VarsEq(ar, br))
	}
}

theorem VarsEqSound(as, bs List[Nat], h VarsEq(as, bs) == true) as == bs {
	cases as {
	case Nil:
		cases bs {
		case Nil:        rfl
		case Cons(b, r): exact False.Rec[motive: func(_ False) { List.Nil == List.Cons(b, r) }](FalseNeTrue(h))
		}
	case Cons(a, ar):
		cases bs {
		case Nil: exact False.Rec[motive: func(_ False) { List.Cons(a, ar) == List.Nil }](FalseNeTrue(h))
		case Cons(b, br):
			cases Nat.Beq(a, b).AndEqTrue(VarsEq(ar, br), h) {
			case Mk(h1, h2):
				rewrite a.EqOfBeq(b, h1), VarsEqSound(ar, br, h2)
			}
		}
	}
}

theorem MonoZero[R CommSemiring](m Mono, xs List[R], h Nat.Beq(m.c, 0) == true) MonoD(m, xs) == 0 {
	show R(OfNat.ofNat(m.c)) * VarsProd(m.vs, xs) == 0
	rewrite m.c.EqOfBeq(0, h)
	exact ZeroMul(VarsProd(m.vs, xs))
}

// AddMono adds a monomial to a polynomial, keeping it sorted, merging
// monomials with the same atoms, and dropping zero ones.
func AddMono(m Mono, p List[Mono]) List[Mono] {
	switch p {
	case Nil:
		if Nat.Beq(m.c, 0) {
			List.Nil
		} else {
			List.Cons(m, List.Nil)
		}
	case Cons(h, r):
		if Nat.Beq(m.c, 0) {
			List.Cons(h, r)
		} else if VarsLt(m.vs, h.vs) {
			List.Cons(m, List.Cons(h, r))
		} else if VarsEq(m.vs, h.vs) {
			List.Cons(Mono{m.c + h.c, h.vs}, r)
		} else {
			List.Cons(h, AddMono(m, r))
		}
	}
}

theorem AddMonoD[R CommSemiring](m Mono, p List[Mono], xs List[R]) PolyD(AddMono(m, p), xs) == MonoD(m, xs) + PolyD(p, xs) {
	induction p {
	case Nil:
		if h := Nat.Beq(m.c, 0) {
			simp only AddMono, IfPos, h
			show 0 == MonoD(m, xs) + 0
			rewrite MonoZero(m, xs, h)
			exact AddZero(R(0)).Symm()
		} else {
			simp only AddMono, IfNeg, h
		}
	case Cons(g, r, ih):
		if h := Nat.Beq(m.c, 0) {
			simp only AddMono, IfPos, h
			rewrite MonoZero(m, xs, h)
			exact ZeroAdd(PolyD(List.Cons(g, r), xs)).Symm()
		} else if h2 := VarsLt(m.vs, g.vs) {
			simp only AddMono, IfNeg, h, IfPos, h2
		} else if h3 := VarsEq(m.vs, g.vs) {
			simp only AddMono, IfNeg, h, h2, IfPos, h3
			// simp has written the coefficient g.c + m.c.
			show R(OfNat.ofNat(g.c+m.c))*VarsProd(g.vs, xs) + PolyD(r, xs) == R(OfNat.ofNat(m.c))*VarsProd(m.vs, xs) + (R(OfNat.ofNat(g.c))*VarsProd(g.vs, xs)+PolyD(r, xs))
			rewrite VarsEqSound(m.vs, g.vs, h3), OfNatAdd[R: R](g.c, m.c), AddMul(R(OfNat.ofNat(g.c)), OfNat.ofNat(m.c), VarsProd(g.vs, xs))
			rewrite AddComm(R(OfNat.ofNat(g.c))*VarsProd(g.vs, xs), R(OfNat.ofNat(m.c))*VarsProd(g.vs, xs))
			exact AddAssoc(R(OfNat.ofNat(m.c))*VarsProd(g.vs, xs), OfNat.ofNat(g.c)*VarsProd(g.vs, xs), PolyD(r, xs))
		} else {
			simp only AddMono, IfNeg, h, h2, h3
			show MonoD(g, xs) + PolyD(AddMono(m, r), xs) == MonoD(m, xs) + (MonoD(g, xs)+PolyD(r, xs))
			rewrite ih
			exact AddLeftComm(MonoD(g, xs), MonoD(m, xs), PolyD(r, xs))
		}
	}
}

// AddPoly merges two sorted polynomials in one pass. Merge is structural
// recursion on the first, with the merge of its tail as a function;
// MergeAux, on the second.
func MergeAux(m Mono, pr List[Mono], f func(List[Mono]) List[Mono], q List[Mono]) List[Mono] {
	switch q {
	case Nil: List.Cons(m, pr)
	case Cons(n, qr):
		if VarsLt(m.vs, n.vs) {
			List.Cons(m, f(List.Cons(n, qr)))
		} else if VarsEq(m.vs, n.vs) {
			List.Cons(Mono{m.c + n.c, n.vs}, f(qr))
		} else {
			List.Cons(n, MergeAux(m, pr, f, qr))
		}
	}
}

func Merge(p List[Mono]) func(List[Mono]) List[Mono] {
	switch p {
	case Nil:         func(q List[Mono]) { q }
	case Cons(m, pr): func(q List[Mono]) { MergeAux(m, pr, Merge(pr), q) }
	}
}

func AddPoly(p, q List[Mono]) List[Mono] { Merge(p)(q) }

theorem MergeAuxD[R CommSemiring](m Mono, pr List[Mono], f func(List[Mono]) List[Mono], q List[Mono], xs List[R], hf forall(q List[Mono]) PolyD(f(q), xs) == PolyD(pr, xs) + PolyD(q, xs)) PolyD(MergeAux(m, pr, f, q), xs) == MonoD(m, xs) + PolyD(pr, xs) + PolyD(q, xs) {
	induction q {
	case Nil:
		show MonoD(m, xs) + PolyD(pr, xs) == MonoD(m, xs) + PolyD(pr, xs) + 0
		exact AddZero(MonoD(m, xs) + PolyD(pr, xs)).Symm()
	case Cons(n, qr, ih):
		if h2 := VarsLt(m.vs, n.vs) {
			simp only MergeAux, IfPos, h2
			show MonoD(m, xs) + PolyD(f(List.Cons(n, qr)), xs) == MonoD(m, xs) + PolyD(pr, xs) + PolyD(List.Cons(n, qr), xs)
			rewrite hf(List.Cons(n, qr))
			exact AddAssoc(MonoD(m, xs), PolyD(pr, xs), PolyD(List.Cons(n, qr), xs)).Symm()
		} else if h3 := VarsEq(m.vs, n.vs) {
			simp only MergeAux, IfNeg, h2, IfPos, h3
			show R(OfNat.ofNat(m.c+n.c))*VarsProd(n.vs, xs) + PolyD(f(qr), xs) == R(OfNat.ofNat(m.c))*VarsProd(m.vs, xs) + PolyD(pr, xs) + (R(OfNat.ofNat(n.c))*VarsProd(n.vs, xs)+PolyD(qr, xs))
			rewrite hf(qr), VarsEqSound(m.vs, n.vs, h3), OfNatAdd[R: R](m.c, n.c), AddMul(R(OfNat.ofNat(m.c)), OfNat.ofNat(n.c), VarsProd(n.vs, xs))
			exact AddAddAddComm(R(OfNat.ofNat(m.c))*VarsProd(n.vs, xs), OfNat.ofNat(n.c)*VarsProd(n.vs, xs), PolyD(pr, xs), PolyD(qr, xs))
		} else {
			simp only MergeAux, IfNeg, h2, h3
			show MonoD(n, xs) + PolyD(MergeAux(m, pr, f, qr), xs) == MonoD(m, xs) + PolyD(pr, xs) + (MonoD(n, xs)+PolyD(qr, xs))
			rewrite ih
			exact AddLeftComm(MonoD(n, xs), MonoD(m, xs)+PolyD(pr, xs), PolyD(qr, xs))
		}
	}
}

theorem AddPolyD[R CommSemiring](p, q List[Mono], xs List[R]) PolyD(AddPoly(p, q), xs) == PolyD(p, xs) + PolyD(q, xs) {
	induction p generalizing q {
	case Nil: exact ZeroAdd(PolyD(q, xs)).Symm()
	case Cons(m, pr, ih):
		show PolyD(MergeAux(m, pr, Merge(pr), q), xs) == MonoD(m, xs) + PolyD(pr, xs) + PolyD(q, xs)
		exact MergeAuxD(m, pr, Merge(pr), q, xs, ih)
	}
}

func MulMono(m Mono, p List[Mono]) List[Mono] {
	switch p {
	case Nil:        List.Nil
	case Cons(h, r): AddMono(Mono{m.c * h.c, MulVars(m.vs, h.vs)}, MulMono(m, r))
	}
}

theorem MonoMulD[R CommSemiring](m, h Mono, xs List[R]) MonoD(Mono{m.c * h.c, MulVars(m.vs, h.vs)}, xs) == MonoD(m, xs) * MonoD(h, xs) {
	show R(OfNat.ofNat(m.c*h.c)) * VarsProd(MulVars(m.vs, h.vs), xs) == R(OfNat.ofNat(m.c)) * VarsProd(m.vs, xs) * (R(OfNat.ofNat(h.c))*VarsProd(h.vs, xs))
	rewrite OfNatMul[R: R](m.c, h.c), MulVarsProd(m.vs, h.vs, xs)
	exact MulMulComm(R(OfNat.ofNat(m.c)), VarsProd(m.vs, xs), OfNat.ofNat(h.c), VarsProd(h.vs, xs)).Symm()
}

theorem MulMonoD[R CommSemiring](m Mono, p List[Mono], xs List[R]) PolyD(MulMono(m, p), xs) == MonoD(m, xs) * PolyD(p, xs) {
	induction p {
	case Nil: exact MulZero(MonoD(m, xs)).Symm()
	case Cons(h, r, ih):
		show PolyD(AddMono(Mono{m.c * h.c, MulVars(m.vs, h.vs)}, MulMono(m, r)), xs) == MonoD(m, xs) * (MonoD(h, xs)+PolyD(r, xs))
		rewrite AddMonoD(Mono{m.c * h.c, MulVars(m.vs, h.vs)}, MulMono(m, r), xs), ih, MonoMulD(m, h, xs)
		exact LeftDistrib(MonoD(m, xs), MonoD(h, xs), PolyD(r, xs)).Symm()
	}
}

func MulPoly(p, q List[Mono]) List[Mono] {
	switch p {
	case Nil:        List.Nil
	case Cons(m, r): AddPoly(MulMono(m, q), MulPoly(r, q))
	}
}

theorem MulPolyD[R CommSemiring](p, q List[Mono], xs List[R]) PolyD(MulPoly(p, q), xs) == PolyD(p, xs) * PolyD(q, xs) {
	induction p {
	case Nil: exact ZeroMul(PolyD(q, xs)).Symm()
	case Cons(m, r, ih):
		show PolyD(AddPoly(MulMono(m, q), MulPoly(r, q)), xs) == (MonoD(m, xs)+PolyD(r, xs)) * PolyD(q, xs)
		rewrite AddPolyD(MulMono(m, q), MulPoly(r, q), xs), MulMonoD(m, q, xs), ih
		exact AddMul(MonoD(m, xs), PolyD(r, xs), PolyD(q, xs)).Symm()
	}
}

func OnePoly() List[Mono] { {Mono{1, List.Nil}} }

theorem OnePolyD[R CommSemiring](xs List[R]) PolyD(OnePoly, xs) == 1 {
	show R(OfNat.ofNat(1))*1 + 0 == 1
	rewrite AddZero(R(OfNat.ofNat(1)) * 1)
	exact MulOne(R(1))
}

func PowPoly(p List[Mono], n Nat) List[Mono] {
	switch n {
	case Zero:    OnePoly
	case Succ(k): MulPoly(PowPoly(p, k), p)
	}
}

theorem PowPolyD[R CommSemiring](p List[Mono], n Nat, xs List[R]) PolyD(PowPoly(p, n), xs) == PolyD(p, xs)^n {
	induction n {
	case Zero:
		rewrite PowZero(PolyD(p, xs))
		exact OnePolyD(xs)
	case Succ(k, ih):
		show PolyD(MulPoly(PowPoly(p, k), p), xs) == PolyD(p, xs)^(k+1)
		rewrite MulPolyD(PowPoly(p, k), p, xs), ih, PowSucc(PolyD(p, xs), k)
	}
}

// The normal form of an expression. Negation and subtraction have none
// in a semiring: Norm and DenoteS agree on them, as zero.
func Norm(e RingExpr) List[Mono] {
	switch e {
	case Atom(i):   {Mono{1, {i}}}
	case Num(n):    AddMono(Mono{n, List.Nil}, List.Nil)
	case Add(a, b): AddPoly(Norm(a), Norm(b))
	case Mul(a, b): MulPoly(Norm(a), Norm(b))
	case Pow(a, n): PowPoly(Norm(a), n)
	case Neg(_):    List.Nil
	case Sub(_, _): List.Nil
	}
}

// DenoteS is the value of an expression in a commutative semiring.
func DenoteS[R CommSemiring](e RingExpr, xs List[R]) R {
	switch e {
	case Atom(i):   RingAtom(xs, i)
	case Num(n):    OfNat.ofNat(n)
	case Add(a, b): DenoteS(a, xs) + DenoteS(b, xs)
	case Mul(a, b): DenoteS(a, xs) * DenoteS(b, xs)
	case Pow(a, n): DenoteS(a, xs)^n
	case Neg(_):    0
	case Sub(_, _): 0
	}
}

theorem NormD[R CommSemiring](e RingExpr, xs List[R]) PolyD(Norm(e), xs) == DenoteS(e, xs) {
	induction e {
	case Atom(i):
		show R(OfNat.ofNat(1))*(RingAtom(xs, i)*1) + 0 == RingAtom(xs, i)
		rewrite AddZero(R(OfNat.ofNat(1)) * (RingAtom(xs, i) * 1)), MulOne(RingAtom(xs, i))
		exact OneMul(RingAtom(xs, i))
	case Num(n):
		show PolyD(AddMono(Mono{n, List.Nil}, List.Nil), xs) == OfNat.ofNat(n)
		rewrite AddMonoD(Mono{n, List.Nil}, List.Nil, xs)
		show R(OfNat.ofNat(n))*1 + 0 == OfNat.ofNat(n)
		rewrite AddZero(R(OfNat.ofNat(n)) * 1)
		exact MulOne(R(OfNat.ofNat(n)))
	case Add(a, b, iha, ihb):
		show PolyD(AddPoly(Norm(a), Norm(b)), xs) == DenoteS(a, xs) + DenoteS(b, xs)
		rewrite AddPolyD(Norm(a), Norm(b), xs), iha, ihb
	case Mul(a, b, iha, ihb):
		show PolyD(MulPoly(Norm(a), Norm(b)), xs) == DenoteS(a, xs) * DenoteS(b, xs)
		rewrite MulPolyD(Norm(a), Norm(b), xs), iha, ihb
	case Pow(a, n, iha):
		show PolyD(PowPoly(Norm(a), n), xs) == DenoteS(a, xs)^n
		rewrite PowPolyD(Norm(a), n, xs), iha
	case Neg(_, _):       rfl
	case Sub(_, _, _, _): rfl
	}
}

// Equality of polynomials, as a Boolean function.
func PolyBeq(p, q List[Mono]) Bool {
	switch p, q {
	case Nil, Nil:                 true
	case Nil, Cons(_, _):          false
	case Cons(_, _), Nil:          false
	case Cons(m, pr), Cons(n, qr): and(and(Nat.Beq(m.c, n.c), VarsEq(m.vs, n.vs)), PolyBeq(pr, qr))
	}
}

theorem PolyBeqSound(p, q List[Mono], h PolyBeq(p, q) == true) p == q {
	cases p {
	case Nil:
		cases q {
		case Nil:        rfl
		case Cons(n, r): exact False.Rec[motive: func(_ False) { List.Nil == List.Cons(n, r) }](FalseNeTrue(h))
		}
	case Cons(m, pr):
		cases q {
		case Nil: exact False.Rec[motive: func(_ False) { List.Cons(m, pr) == List.Nil }](FalseNeTrue(h))
		case Cons(n, qr):
			cases and(Nat.Beq(m.c, n.c), VarsEq(m.vs, n.vs)).AndEqTrue(PolyBeq(pr, qr), h) {
			case Mk(h1, h2):
				cases Nat.Beq(m.c, n.c).AndEqTrue(VarsEq(m.vs, n.vs), h1) {
				case Mk(hc, hv):
					cases m {
					case Mk(mc, mvs):
						cases n {
						case Mk(nc, nvs):
							rewrite mc.EqOfBeq(nc, hc), VarsEqSound(mvs, nvs, hv), PolyBeqSound(pr, qr, h2)
						}
					}
				}
			}
		}
	}
}

// RingCheck compares the normal forms, by computation.
func RingCheck(a, b RingExpr) Bool { PolyBeq(Norm(a), Norm(b)) }

theorem RingCheckSound[R CommSemiring](a, b RingExpr, xs List[R], h RingCheck(a, b) == true) DenoteS(a, xs) == DenoteS(b, xs) {
	rewrite <-NormD(a, xs), <-NormD(b, xs), PolyBeqSound(Norm(a), Norm(b), h)
}

// Laws of commutative rings, for the differences P - N.
theorem AddAddAddComm[R CommSemiring](a, b, c, d R) a + b + (c+d) == a + c + (b+d) {
	rewrite AddAssoc(a, b, c+d), AddLeftComm(b, c, d), <-AddAssoc(a, c, b+d)
}

theorem NegAdd[R CommRing](a R) -a + a == 0 {
	rewrite AddComm(-a, a)
	exact AddNeg(a)
}

// b is the negation of a if they add up to zero.
theorem NegUnique[R CommRing](a, b R, h a + b == 0) b == -a {
	calc {
		b == 0 + b      : ZeroAdd(b).Symm()
		_ == -a + a + b : proof { rewrite NegAdd(a) }
		_ == -a + (a+b) : AddAssoc(-a, a, b)
		_ == -a + 0     : proof { rewrite h }
		_ == -a         : AddZero(-a)
	}
}

theorem NegNeg[R CommRing](a R) -(-a) == a {
	exact NegUnique(-a, a, NegAdd(a)).Symm()
}

theorem NegAddDist[R CommRing](a, b R) -(a + b) == -a + -b {
	exact NegUnique(
		a+b,
		-a + -b,
		proof {
			rewrite AddAddAddComm(a, b, -a, -b), AddNeg(a), AddNeg(b)
			exact ZeroAdd(R(0))
		},
	).Symm()
}

theorem MulNeg[R CommRing](a, b R) a * -b == -(a * b) {
	exact NegUnique(
		a*b,
		a*-b,
		proof {
			rewrite <-LeftDistrib(a, b, -b), AddNeg(b)
			exact MulZero(a)
		},
	)
}

theorem NegMul[R CommRing](a, b R) -a * b == -(a * b) {
	rewrite MulComm(-a, b), MulComm(a, b)
	exact MulNeg(b, a)
}

theorem SubZero[R CommRing](a R) a - 0 == a {
	rewrite SubEq(a, 0), NegUnique(R(0), R(0), AddZero(R(0))).Symm()
	exact AddZero(a)
}

// In a ring, an expression is a difference p - n of two polynomials.
type PolyPair struct {
	p, n List[Mono]
}

func AddPair(x, y PolyPair) PolyPair { PolyPair{AddPoly(x.p, y.p), AddPoly(x.n, y.n)} }

func MulPair(x, y PolyPair) PolyPair {
	PolyPair{AddPoly(MulPoly(x.p, y.p), MulPoly(x.n, y.n)), AddPoly(MulPoly(x.p, y.n), MulPoly(x.n, y.p))}
}

func NegPair(x PolyPair) PolyPair { PolyPair{x.n, x.p} }

func PowPair(x PolyPair, n Nat) PolyPair {
	switch n {
	case Zero:    PolyPair{OnePoly, List.Nil}
	case Succ(k): MulPair(PowPair(x, k), x)
	}
}

func NormPair(e RingExpr) PolyPair {
	switch e {
	case Atom(i):   PolyPair{Norm(RingExpr.Atom(i)), List.Nil}
	case Num(n):    PolyPair{Norm(RingExpr.Num(n)), List.Nil}
	case Add(a, b): AddPair(NormPair(a), NormPair(b))
	case Mul(a, b): MulPair(NormPair(a), NormPair(b))
	case Pow(a, n): PowPair(NormPair(a), n)
	case Neg(a):    NegPair(NormPair(a))
	case Sub(a, b): AddPair(NormPair(a), NegPair(NormPair(b)))
	}
}

func PairD[R CommRing](x PolyPair, xs List[R]) R { PolyD(x.p, xs) - PolyD(x.n, xs) }

// DenoteR is the value of an expression in a commutative ring.
func DenoteR[R CommRing](e RingExpr, xs List[R]) R {
	switch e {
	case Atom(i):   RingAtom(xs, i)
	case Num(n):    OfNat.ofNat(n)
	case Add(a, b): DenoteR(a, xs) + DenoteR(b, xs)
	case Mul(a, b): DenoteR(a, xs) * DenoteR(b, xs)
	case Pow(a, n): DenoteR(a, xs)^n
	case Neg(a):    -DenoteR(a, xs)
	case Sub(a, b): DenoteR(a, xs) - DenoteR(b, xs)
	}
}

theorem AddPairD[R CommRing](x, y PolyPair, xs List[R]) PairD(AddPair(x, y), xs) == PairD(x, xs) + PairD(y, xs) {
	show PolyD(AddPoly(x.p, y.p), xs) - PolyD(AddPoly(x.n, y.n), xs) == PolyD(x.p, xs) - PolyD(x.n, xs) + (PolyD(y.p, xs)-PolyD(y.n, xs))
	rewrite AddPolyD(x.p, y.p, xs), AddPolyD(x.n, y.n, xs)
	rewrite SubEq(PolyD(x.p, xs)+PolyD(y.p, xs), PolyD(x.n, xs)+PolyD(y.n, xs)), SubEq(PolyD(x.p, xs), PolyD(x.n, xs)), SubEq(PolyD(y.p, xs), PolyD(y.n, xs))
	rewrite NegAddDist(PolyD(x.n, xs), PolyD(y.n, xs))
	exact AddAddAddComm(PolyD(x.p, xs), PolyD(y.p, xs), -PolyD(x.n, xs), -PolyD(y.n, xs))
}

theorem NegPairD[R CommRing](x PolyPair, xs List[R]) PairD(NegPair(x), xs) == -PairD(x, xs) {
	show PolyD(x.n, xs) - PolyD(x.p, xs) == -(PolyD(x.p, xs) - PolyD(x.n, xs))
	rewrite SubEq(PolyD(x.n, xs), PolyD(x.p, xs)), SubEq(PolyD(x.p, xs), PolyD(x.n, xs)), NegAddDist(PolyD(x.p, xs), -PolyD(x.n, xs)), NegNeg(PolyD(x.n, xs))
	exact AddComm(PolyD(x.n, xs), -PolyD(x.p, xs))
}

// (a - b) * (c - d) == (a*c + b*d) - (a*d + b*c)
theorem MulSubSub[R CommRing](a, b, c, d R) (a + -b) * (c + -d) == a * c + b * d + -(a*d+b*c) {
	rewrite AddMul(a, -b, c + -d), LeftDistrib(a, c, -d), LeftDistrib(-b, c, -d)
	rewrite MulNeg(a, d), NegMul(b, c), NegMul(b, -d), MulNeg(b, d), NegNeg(b * d), NegAddDist(a*d, b*c)
	rewrite AddComm(-(b * c), b*d)
	exact AddAddAddComm(a*c, -(a * d), b*d, -(b * c))
}

theorem MulPairD[R CommRing](x, y PolyPair, xs List[R]) PairD(MulPair(x, y), xs) == PairD(x, xs) * PairD(y, xs) {
	show PolyD(AddPoly(MulPoly(x.p, y.p), MulPoly(x.n, y.n)), xs) - PolyD(AddPoly(MulPoly(x.p, y.n), MulPoly(x.n, y.p)), xs) == (PolyD(x.p, xs)-PolyD(x.n, xs))*(PolyD(y.p, xs)-PolyD(y.n, xs))
	rewrite AddPolyD(MulPoly(x.p, y.p), MulPoly(x.n, y.n), xs), AddPolyD(MulPoly(x.p, y.n), MulPoly(x.n, y.p), xs)
	rewrite MulPolyD(x.p, y.p, xs), MulPolyD(x.n, y.n, xs), MulPolyD(x.p, y.n, xs), MulPolyD(x.n, y.p, xs)
	rewrite SubEq(PolyD(x.p, xs), PolyD(x.n, xs)), SubEq(PolyD(y.p, xs), PolyD(y.n, xs))
	rewrite SubEq(PolyD(x.p, xs)*PolyD(y.p, xs)+PolyD(x.n, xs)*PolyD(y.n, xs), PolyD(x.p, xs)*PolyD(y.n, xs)+PolyD(x.n, xs)*PolyD(y.p, xs))
	exact MulSubSub(PolyD(x.p, xs), PolyD(x.n, xs), PolyD(y.p, xs), PolyD(y.n, xs)).Symm()
}

theorem PowPairD[R CommRing](x PolyPair, n Nat, xs List[R]) PairD(PowPair(x, n), xs) == PairD(x, xs)^n {
	induction n {
	case Zero:
		show PolyD(OnePoly, xs) - 0 == PairD(x, xs)^0
		rewrite SubZero(PolyD(OnePoly, xs)), OnePolyD(xs), PowZero(PairD(x, xs))
	case Succ(k, ih):
		show PairD(MulPair(PowPair(x, k), x), xs) == PairD(x, xs)^(k+1)
		rewrite MulPairD(PowPair(x, k), x, xs), ih, PowSucc(PairD(x, xs), k)
	}
}

theorem NormPairD[R CommRing](e RingExpr, xs List[R]) PairD(NormPair(e), xs) == DenoteR(e, xs) {
	induction e {
	case Atom(i):
		show PolyD(Norm(RingExpr.Atom(i)), xs) - 0 == RingAtom(xs, i)
		rewrite SubZero(PolyD(Norm(RingExpr.Atom(i)), xs))
		exact NormD(RingExpr.Atom(i), xs)
	case Num(n):
		show PolyD(Norm(RingExpr.Num(n)), xs) - 0 == OfNat.ofNat(n)
		rewrite SubZero(PolyD(Norm(RingExpr.Num(n)), xs))
		exact NormD(RingExpr.Num(n), xs)
	case Add(a, b, iha, ihb):
		show PairD(AddPair(NormPair(a), NormPair(b)), xs) == DenoteR(a, xs) + DenoteR(b, xs)
		rewrite AddPairD(NormPair(a), NormPair(b), xs), iha, ihb
	case Mul(a, b, iha, ihb):
		show PairD(MulPair(NormPair(a), NormPair(b)), xs) == DenoteR(a, xs) * DenoteR(b, xs)
		rewrite MulPairD(NormPair(a), NormPair(b), xs), iha, ihb
	case Pow(a, n, iha):
		show PairD(PowPair(NormPair(a), n), xs) == DenoteR(a, xs)^n
		rewrite PowPairD(NormPair(a), n, xs), iha
	case Neg(a, iha):
		show PairD(NegPair(NormPair(a)), xs) == -DenoteR(a, xs)
		rewrite NegPairD(NormPair(a), xs), iha
	case Sub(a, b, iha, ihb):
		show PairD(AddPair(NormPair(a), NegPair(NormPair(b))), xs) == DenoteR(a, xs) - DenoteR(b, xs)
		rewrite AddPairD(NormPair(a), NegPair(NormPair(b)), xs), NegPairD(NormPair(b), xs), iha, ihb, SubEq(DenoteR(a, xs), DenoteR(b, xs))
	}
}

// p1 + n2 == p2 + n1 gives p1 - n1 == p2 - n2.
theorem SubOfAddEq[R CommRing](p1, n1, p2, n2 R, h p1 + n2 == p2 + n1) p1 - n1 == p2 - n2 {
	var shift forall(a, b, c R) a + -c == a + b + (-b + -c) = func(a, b, c R) {
		proof {
			rewrite AddAssoc(a, b, -b + -c), <-AddAssoc(b, -b, -c), AddNeg(b), ZeroAdd(-c)
		}
	}
	rewrite SubEq(p1, n1), SubEq(p2, n2), shift(p1, n2, n1), shift(p2, n1, n2), h, AddComm(-n2, -n1)
}

// RingCheckR compares p(a) + n(b) with p(b) + n(a), by computation.
func RingCheckR(a, b RingExpr) Bool {
	PolyBeq(AddPoly(NormPair(a).p, NormPair(b).n), AddPoly(NormPair(b).p, NormPair(a).n))
}

theorem RingCheckRSound[R CommRing](a, b RingExpr, xs List[R], h RingCheckR(a, b) == true) DenoteR(a, xs) == DenoteR(b, xs) {
	var e PolyD(AddPoly(NormPair(a).p, NormPair(b).n), xs) == PolyD(AddPoly(NormPair(b).p, NormPair(a).n), xs) = CongrArg(func(p List[Mono]) { PolyD(p, xs) }, PolyBeqSound(_, _, h))
	rewrite AddPolyD(NormPair(a).p, NormPair(b).n, xs), AddPolyD(NormPair(b).p, NormPair(a).n, xs) at e
	rewrite <-NormPairD(a, xs), <-NormPairD(b, xs)
	exact SubOfAddEq(PolyD(NormPair(a).p, xs), PolyD(NormPair(a).n, xs), PolyD(NormPair(b).p, xs), PolyD(NormPair(b).n, xs), e)
}
