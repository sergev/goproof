// Theorem Proving in Lean 4, "Inductive Types", exercises.
package indtypes

import "std/classical"

// Exercise 1: more operations on MyNat, and their properties.

instance MyNatMul Mul[MyNat] {mul: MyNat.Mul}

func (m MyNat) Mul(n MyNat) MyNat {
	switch n {
	case Zero:    MyNat.Zero
	case Succ(k): m.Mul(k).Add(m) // + would need MyNatAdd checked first
	}
}

func (n MyNat) Pred() MyNat {
	switch n {
	case Zero:    MyNat.Zero
	case Succ(k): k
	}
}

// Truncated subtraction: m - n is Zero when n >= m.
func (m MyNat) Sub(n MyNat) MyNat {
	switch n {
	case Zero:    m
	case Succ(k): m.Sub(k).Pred()
	}
}

func (m MyNat) Pow(n MyNat) MyNat {
	switch n {
	case Zero:    MyNat.Succ(Zero)
	case Succ(k): m.Pow(k) * m
	}
}

func One() MyNat { MyNat.Succ(Zero) }

theorem MulZero(m MyNat) m * MyNat.Zero == MyNat.Zero { rfl }

theorem MulSucc(m, n MyNat) m*MyNat.Succ(n) == m*n + m { rfl }

theorem ZeroMul(n MyNat) MyNat.Zero * n == MyNat.Zero {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): rewrite MulSucc, ih
	}
}

theorem MulOne(m MyNat) m * One == m {
	unfold One
	rewrite MulSucc, MulZero, ZeroAdd
}

theorem SuccMul(m, n MyNat) MyNat.Succ(m)*n == m*n + n {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		rewrite MulSucc(MyNat.Succ(m), k), ih, MulSucc(m, k)
		rewrite AddSucc(m*k+k, m), AddSucc(m*k+m, k)
		rewrite AddAssoc(m*k, k, m), AddAssoc(m*k, m, k), AddComm(k, m)
	}
}

theorem MulComm(m, n MyNat) m * n == n * m {
	induction n {
	case Zero:        rewrite ZeroMul
	case Succ(k, ih): rewrite MulSucc, SuccMul, ih
	}
}

theorem MulAdd(m, n, k MyNat) m*(n+k) == m*n + m*k {
	induction k {
	case Zero: rfl
	case Succ(j, ih):
		rewrite AddSucc(n, j), MulSucc(m, n+j), MulSucc(m, j), ih, AddAssoc
	}
}

theorem MulAssoc(m, n, k MyNat) m * n * k == m * (n*k) {
	induction k {
	case Zero: rfl
	case Succ(j, ih):
		rewrite MulSucc(m*n, j), MulSucc(n, j), MulAdd(m, n*j, n), ih
	}
}

theorem PredSucc(n MyNat) MyNat.Succ(n).Pred() == n { rfl }

theorem SuccSubSucc(m, n MyNat) MyNat.Succ(m).Sub(MyNat.Succ(n)) == m.Sub(n) {
	induction n {
	case Zero: rfl
	case Succ(k, ih):
		show MyNat.Succ(m).Sub(MyNat.Succ(k)).Pred() == m.Sub(MyNat.Succ(k))
		rewrite ih
	}
}

theorem SubSelf(n MyNat) n.Sub(n) == MyNat.Zero {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): rewrite SuccSubSucc, ih
	}
}

theorem ZeroSub(n MyNat) MyNat.Zero.Sub(n) == MyNat.Zero {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): show MyNat.Zero.Sub(k).Pred() == MyNat.Zero; rewrite ih
	}
}

theorem PowZero(m MyNat) m.Pow(MyNat.Zero) == One { rfl }

theorem PowSucc(m, n MyNat) m.Pow(MyNat.Succ(n)) == m.Pow(n) * m { rfl }

theorem PowAdd(m, n, k MyNat) m.Pow(n + k) == m.Pow(n) * m.Pow(k) {
	induction k {
	case Zero:        rewrite MulOne
	case Succ(j, ih): rewrite AddSucc, PowSucc, PowSucc, ih, MulAssoc
	}
}

// Exercise 2: length and reverse on lists.

var [A Type]

func (xs MyList[A]) Length() Nat {
	switch xs {
	case Nil:        0
	case Cons(_, t): t.Length() + 1
	}
}

// The book's reverse uses an accumulator; this one appends.
func (xs MyList[A]) Reverse() MyList[A] {
	switch xs {
	case Nil:        MyList.Nil
	case Cons(x, t): t.Reverse().Append(MyList.Cons(x, MyList.Nil))
	}
}

theorem (xs MyList[A]) LengthAppend(ys MyList[A]) xs.Append(ys).Length() == xs.Length() + ys.Length() {
	induction xs {
	case Nil: simp MyList.Append, MyList.Length
	case Cons(x, t, ih):
		show t.Append(ys).Length() + 1 == t.Length() + 1 + ys.Length()
		rewrite ih
		omega
	}
}

theorem (xs MyList[A]) LengthReverse() xs.Reverse().Length() == xs.Length() {
	induction xs {
	case Nil: rfl
	case Cons(x, t, ih):
		unfold MyList.Reverse
		rewrite MyList.LengthAppend, ih
	}
}

theorem (xs MyList[A]) ReverseAppend(ys MyList[A]) xs.Append(ys).Reverse() == ys.Reverse().Append(xs.Reverse()) {
	induction xs {
	case Nil: unfold MyList.Append, MyList.Reverse; rewrite MyList.AppendNil
	case Cons(x, t, ih):
		unfold MyList.Append, MyList.Reverse
		rewrite ih, MyList.AppendAssoc
	}
}

theorem (xs MyList[A]) ReverseReverse() xs.Reverse().Reverse() == xs {
	induction xs {
	case Nil: rfl
	case Cons(x, t, ih):
		unfold MyList.Reverse
		rewrite MyList.ReverseAppend, ih
	}
}

// Exercise 3: terms, and their evaluation.

type Term inductive {
	Const(n Nat)
	Var(n Nat)
	Plus(s, t Term)
	Times(s, t Term)
}

func (t Term) Eval(v func(Nat) Nat) Nat {
	switch t {
	case Const(n):    n
	case Var(n):      v(n)
	case Plus(s, u):  s.Eval(v) + u.Eval(v)
	case Times(s, u): s.Eval(v) * u.Eval(v)
	}
}

// x0 = 5, x1 = 7: (x0 + 3) * x1 is 56.
#eval Term.Times(Plus(Var(0), Const(3)), Var(1)).Eval(func(n Nat) { if n == 0 { 5 } else { 7 } })

// Exercise 4: propositional formulas.

type Formula inductive {
	Var(n Nat)
	Bot
	Not(a Formula)
	And(a, b Formula)
	Or(a, b Formula)
	Imp(a, b Formula)
}

func (f Formula) Eval(v func(Nat) Bool) Bool {
	switch f {
	case Var(n):    v(n)
	case Bot:       false
	case Not(a):    not(a.Eval(v))
	case And(a, b): and(a.Eval(v), b.Eval(v))
	case Or(a, b):  or(a.Eval(v), b.Eval(v))
	case Imp(a, b): or(not(a.Eval(v)), b.Eval(v))
	}
}

// Complexity: the number of connectives, and the depth.

func max(a, b Nat) Nat { if a <= b { b } else { a } }

func (f Formula) Size() Nat {
	switch f {
	case Var(_):    0
	case Bot:       0
	case Not(a):    a.Size() + 1
	case And(a, b): a.Size() + b.Size() + 1
	case Or(a, b):  a.Size() + b.Size() + 1
	case Imp(a, b): a.Size() + b.Size() + 1
	}
}

func (f Formula) Depth() Nat {
	switch f {
	case Var(_):    0
	case Bot:       0
	case Not(a):    a.Depth() + 1
	case And(a, b): max(a.Depth(), b.Depth()) + 1
	case Or(a, b):  max(a.Depth(), b.Depth()) + 1
	case Imp(a, b): max(a.Depth(), b.Depth()) + 1
	}
}

// Substitution of g for the variable n.
func (f Formula) Subst(n Nat, g Formula) Formula {
	switch f {
	case Var(m):    if m == n { g } else { Formula.Var(m) }
	case Bot:       Formula.Bot
	case Not(a):    Formula.Not(a.Subst(n, g))
	case And(a, b): Formula.And(a.Subst(n, g), b.Subst(n, g))
	case Or(a, b):  Formula.Or(a.Subst(n, g), b.Subst(n, g))
	case Imp(a, b): Formula.Imp(a.Subst(n, g), b.Subst(n, g))
	}
}

// Substituting a variable for itself changes nothing.
theorem (f Formula) SubstVar(n Nat) f.Subst(n, Formula.Var(n)) == f {
	induction f {
	case Var(m):
		unfold Formula.Subst
		cases classical.Em(m == n) {
		case Inl(h): rewrite h; exact IteSame(_, _)
		case Inr(h): exact IteNeg(_, _, _, h)
		}
	case Bot:               rfl
	case Not(a, ih):        unfold Formula.Subst; rewrite ih
	case And(a, b, ia, ib): unfold Formula.Subst; rewrite ia, ib
	case Or(a, b, ia, ib):  unfold Formula.Subst; rewrite ia, ib
	case Imp(a, b, ia, ib): unfold Formula.Subst; rewrite ia, ib
	}
}

// The prelude has no lemmas about if yet.
theorem IteSame[c Prop](d Decidable[c], t A) Ite(c, d, t, t) == t {
	cases d
	all { rfl }
}

theorem IteNeg[c Prop](d Decidable[c], t, e A, hn !c) Ite(c, d, t, e) == e {
	cases d {
	case IsFalse(_): rfl
	case IsTrue(hc): contradiction
	}
}

#eval Formula.Imp(Var(0), Var(1)).Subst(1, Formula.Not(Var(0))).Size() // 2
