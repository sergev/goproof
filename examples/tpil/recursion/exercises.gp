// Theorem Proving in Lean 4, "Induction and Recursion", exercises.
package recursion

// Exercise 1: properties of add and mul, proved by recursive theorems:
// each proof is a function defined by pattern matching.

theorem SuccAdd(m, n Nat) add(Nat.Succ(m), n) == Nat.Succ(add(m, n)) {
	exact switch n {
	case Zero:    Eq.Refl
	case Succ(k): CongrArg(Nat.Succ, SuccAdd(m, k))
	}
}

theorem AddComm(m, n Nat) add(m, n) == add(n, m) {
	exact switch n {
	case Zero:    ZeroAdd(m).Symm()
	case Succ(k): CongrArg(Nat.Succ, AddComm(m, k)).Trans(SuccAdd(k, m).Symm())
	}
}

theorem AddAssoc(m, n, k Nat) add(add(m, n), k) == add(m, add(n, k)) {
	exact switch k {
	case Zero:    Eq.Refl
	case Succ(j): CongrArg(Nat.Succ, AddAssoc(m, n, j))
	}
}

theorem MulZero(n Nat) mul(n, Zero) == Zero { rfl }

theorem ZeroMul(n Nat) mul(Zero, n) == Zero {
	exact switch n {
	case Zero:    Eq.Refl
	case Succ(k): ZeroMul(k)
	}
}

theorem MulOne(n Nat) mul(n, Nat.Succ(Zero)) == n {
	exact ZeroAdd(n)
}

func Exp(m, n Nat) Nat {
	switch n {
	case Zero:    Nat.Succ(Zero)
	case Succ(k): mul(Exp(m, k), m)
	}
}

theorem ExpOne(m Nat) Exp(m, Nat.Succ(Zero)) == m {
	exact ZeroAdd(m)
}

// Exercise 2: reverse is an involution.

var [A Type]

func Reverse(xs List[A]) List[A] {
	switch xs {
	case Nil:        Nil
	case Cons(x, t): Append(Reverse(t), {x})
	}
}

theorem AppendNil(xs List[A]) Append(xs, Nil) == xs {
	induction xs {
	case Nil:            rfl
	case Cons(x, t, ih): unfold Append; rewrite ih
	}
}

theorem AppendAssoc(xs, ys, zs List[A]) Append(Append(xs, ys), zs) == Append(xs, Append(ys, zs)) {
	induction xs {
	case Nil:            rfl
	case Cons(x, t, ih): unfold Append; rewrite ih
	}
}

theorem ReverseAppend(xs, ys List[A]) Reverse(Append(xs, ys)) == Append(Reverse(ys), Reverse(xs)) {
	induction xs {
	case Nil: unfold Append, Reverse; rewrite AppendNil
	case Cons(x, t, ih):
		unfold Append, Reverse
		rewrite ih, AppendAssoc
	}
}

theorem ReverseReverse(xs List[A]) Reverse(Reverse(xs)) == xs {
	induction xs {
	case Nil: rfl
	case Cons(x, t, ih):
		unfold Reverse
		rewrite ReverseAppend, ih
	}
}

// Exercise 3: well-founded recursion on our own. MyAcc is Acc, and
// MyFix is WellFounded.Fix, through the recursor of MyAcc. With r the
// order < on Nat, MyFix is course-of-values recursion.

type MyAcc[T Type, r func(T, T) Prop] inductive(x T) Prop {
	Intro(h forall(y T) r(y, x) -> MyAcc[T, r](y)) : MyAcc[T, r](x)
}

func MyFixAcc[r func(A, A) Prop, C func(A) Type, x A](F func(x A, f func(y A, h r(y, x)) C(y)) C(x), a MyAcc[A, r](x)) C(x) {
	MyAcc.Rec[motive: func(x A, _ MyAcc[A, r](x)) { C(x) }](func[x1 A](_ forall(y A) r(y, x1) -> MyAcc[A, r](y), ih func(y A, h r(y, x1)) C(y)) { F(x1, ih) }, a)
}

func MyFix[r func(A, A) Prop, C func(A) Type](wf forall(x A) MyAcc[A, r](x), F func(x A, f func(y A, h r(y, x)) C(y)) C(x), x A) C(x) {
	MyFixAcc(F, wf(x))
}

theorem NatAccBelow(n Nat) forall(m Nat) m < n -> MyAcc[Nat, Nat.Lt](m) {
	induction n {
	case Zero: intro m, h; exfalso; omega
	case Succ(k, ih):
		intro m, h
		exact MyAcc.Intro(func(y Nat, hy y < m) { ih(y, proof { show y < k; omega }) })
	}
}

theorem NatAcc(n Nat) MyAcc[Nat, Nat.Lt](n) {
	exact NatAccBelow(n+1, n, Nat.LtSuccSelf(n))
}

func MyDiv(x, y Nat) Nat {
	MyFix[C: func(_ Nat) { Nat -> Nat }](NatAcc, DivF, x, y)
}

theorem MyDiv82() MyDiv(8, 2) == 4 { rfl }

// Exercise 4: appending vectors. With the length m + n, the recursion
// on the first vector follows the recursion of +, and no auxiliary
// function is needed.

func (v Vect[A](n)) VAppend[n, m Nat](w Vect[A](m)) Vect[A](m + n) {
	switch v {
	case Nil:         w
	case Cons(a, as): Cons(a, as.VAppend(w))
	}
}

#eval Vect.Cons(1, Cons(2, Nil)).VAppend(Vect.Cons(3, Nil)) // Vect.Cons(1, Vect.Cons(2, Vect.Cons(3, Vect.Nil)))

// Exercise 5: arithmetic expressions.

type Expr inductive {
	Const(n Nat)
	Var(n Nat)
	Plus(a, b Expr)
	Times(a, b Expr)
}

func SampleExpr() Expr {
	Expr.Plus(Times(Var(0), Const(7)), Times(Const(2), Var(1)))
}

func (e Expr) Eval(v func(Nat) Nat) Nat {
	switch e {
	case Const(n):    n
	case Var(n):      v(n)
	case Plus(a, b):  a.Eval(v) + b.Eval(v)
	case Times(a, b): a.Eval(v) * b.Eval(v)
	}
}

func SampleVal(n Nat) Nat {
	switch n {
	case 0:  5
	case 1:  6
	default: 0
	}
}

#eval SampleExpr.Eval(SampleVal) // 47

func (e Expr) SimpConst() Expr {
	switch e {
	case Plus(Const(n1), Const(n2)):  Expr.Const(n1 + n2)
	case Times(Const(n1), Const(n2)): Expr.Const(n1 * n2)
	default:                          e
	}
}

func (e Expr) Fuse() Expr {
	switch e {
	case Plus(a, b):  Expr.Plus(a.Fuse(), b.Fuse()).SimpConst()
	case Times(a, b): Expr.Times(a.Fuse(), b.Fuse()).SimpConst()
	default:          e
	}
}

#eval Expr.Plus(Const(2), Times(Const(3), Const(4))).Fuse() // Expr.Const(14)

theorem (e Expr) SimpConstEq(v func(Nat) Nat) e.SimpConst().Eval(v) == e.Eval(v) {
	cases e {
	case Const(_): rfl
	case Var(_):   rfl
	case Plus(a, b):
		cases a
		all { cases b }
		all { rfl }
	case Times(a, b):
		cases a
		all { cases b }
		all { rfl }
	}
}

theorem (e Expr) FuseEq(v func(Nat) Nat) e.Fuse().Eval(v) == e.Eval(v) {
	induction e {
	case Const(_): rfl
	case Var(_):   rfl
	case Plus(a, b, ia, ib):
		unfold Expr.Fuse
		rewrite Expr.SimpConstEq
		show a.Fuse().Eval(v) + b.Fuse().Eval(v) == a.Eval(v) + b.Eval(v)
		rewrite ia, ib
	case Times(a, b, ia, ib):
		unfold Expr.Fuse
		rewrite Expr.SimpConstEq
		show a.Fuse().Eval(v) * b.Fuse().Eval(v) == a.Eval(v) * b.Eval(v)
		rewrite ia, ib
	}
}
