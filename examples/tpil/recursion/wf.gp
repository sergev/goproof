// Theorem Proving in Lean 4, "Induction and Recursion": well-founded
// recursion, and mutual and nested recursion.
package recursion

// Well-founded recursion by hand: WellFounded.Fix over Nat's <.

theorem DivLemma[x, y Nat](h 0 < y && y <= x) x - y < x {
	omega
}

func DivF(x Nat, f func(x1 Nat, h x1 < x) Nat -> Nat, y Nat) Nat {
	if h := 0 < y && y <= x { f(x-y, DivLemma(h), y) + 1 } else { 0 }
}

func DivFix(x, y Nat) Nat {
	NatLtWf().Fix[C: func(_ Nat) { Nat -> Nat }](DivF, x, y)
}

// Unlike Lean, the kernel unfolds the proof of well-foundedness, so this
// computes.
theorem DivFix82() DivFix(8, 2) == 4 { rfl }

// The same with a decreasing clause: the elaborator builds the Fix, and
// omega proves x - y < x from h.
func Div(x, y Nat) Nat decreasing x {
	if h := 0 < y && y <= x { Div(x-y, y) + 1 } else { 0 }
}

#eval Div(8, 2) // 4

// simp does not rewrite the condition of a dependent if, so a lemma
// selects the branch.
theorem DivEq(x, y Nat, h 0 < y && y <= x) Div(x, y) == Div(x-y, y) + 1 {
	unfold Div
	exact DitePos(_, _, _, h)
}

theorem DitePos[A Type, c Prop](d Decidable[c], t func(h c) A, e func(h !c) A, hc c) Dite(c, d, t, e) == t(hc) {
	cases d {
	case IsFalse(hn): contradiction
	case IsTrue(_):   rfl
	}
}

func NatToBin(n Nat) List[Nat] decreasing n {
	switch n {
	case 0:     {0}
	case 1:     {1}
	case n + 2: Append(NatToBin((n + 2)/2), {n % 2})
	}
}

// The book evaluates NatToBin(1234567); the kernel unfolds the proof of
// well-foundedness, in steps linear in the measure, so that is too slow.
#eval NatToBin(1000) // {1, 1, 1, 1, 1, 0, 1, 0, 0, 0} // {1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1}

// Lexicographic order on a pair of measures.
func Ack(x, y Nat) Nat decreasing {x, y} {
	switch x, y {
	case 0, y:         y + 1
	case x + 1, 0:     Ack(x, 1)
	case x + 1, y + 1: Ack(x, Ack(x+1, y))
	}
}

#eval Ack(2, 5) // 13; Ack(3, 3) is already too slow // 253

// The book uses fun_induction; here, induction on x, then on y.
theorem AckGtZero(x, y Nat) Ack(x, y) > 0 {
	induction x generalizing y {
	case Zero:
		unfold Ack
		omega
	case Succ(x, ih):
		induction y {
		case Zero:       unfold Ack; exact ih(1)
		case Succ(y, _): unfold Ack; exact ih(_)
		}
	}
}

// Case analysis over five Booleans: 32 cases, each by computation.
func F(b1, b2, b3, b4, b5 Bool) Bool {
	switch b1, b2, b3, b4, b5 {
	case true, _, _, _, _: true
	case _, true, _, _, _: true
	case _, _, true, _, _: true
	case _, _, _, true, _: true
	case _, _, _, _, x:    x
	}
}

theorem FOr(b1, b2, b3, b4, b5 Bool) F(b1, b2, b3, b4, b5) == or(b1, or(b2, or(b3, or(b4, b5)))) {
	cases b1
	all { cases b2 }
	all { cases b3 }
	all { cases b4 }
	all { cases b5 }
	all { rfl }
}

// Mutual recursion.

func Even(n Nat) Bool {
	switch n {
	case 0:     true
	case n + 1: Odd(n)
	}
}

func Odd(n Nat) Bool {
	switch n {
	case 0:     false
	case n + 1: Even(n)
	}
}

theorem EvenSucc(a Nat) Even(a + 1) == Odd(a) { simp Even }
theorem OddSucc(a Nat) Odd(a + 1) == Even(a) { simp Odd }

theorem EvenEqNotOdd(a Nat) Even(a) == not(Odd(a)) {
	induction a {
	case Zero: rfl
	case Succ(k, ih):
		rewrite EvenSucc, OddSucc, ih
		cases Odd(k)
		all { rfl }
	}
}

type IsEven inductive(n Nat) Prop {
	Zero             : IsEven(0)
	Succ(h IsOdd(n)) : IsEven(n + 1)
}

type IsOdd inductive(n Nat) Prop {
	Succ(h IsEven(n)) : IsOdd(n + 1)
}

theorem NotOddZero() !IsOdd(0) {
	intro h
	cases h
}

theorem EvenOfOddSucc(n Nat, h IsOdd(n + 1)) IsEven(n) {
	cases h {
	case Succ(h): exact h
	}
}

theorem OddOfEvenSucc(n Nat, h IsEven(n + 1)) IsOdd(n) {
	cases h {
	case Succ(h): exact h
	}
}

// Nested inductive types: a term's arguments are a list of terms.

type Term inductive {
	Const(name String)
	App(f String, args List[Term])
}

func (t Term) NumConsts() Nat {
	switch t {
	case Const(_):   1
	case App(_, cs): cs.NumConsts()
	}
}

func (cs Term.List) NumConsts() Nat {
	switch cs {
	case Nil:         0
	case Cons(c, cs): c.NumConsts() + cs.NumConsts()
	}
}

func Sample() Term { Term.App("f", {Term.App("g", {Term.Const("x")}), Term.Const("y")}) }

#eval Sample.NumConsts() // 2

func (t Term) ReplaceConst(a, b String) Term {
	switch t {
	case Const(c):   if a == c { Term.Const(b) } else { Term.Const(c) }
	case App(f, cs): Term.App(f, cs.ReplaceConst(a, b))
	}
}

func (cs Term.List) ReplaceConst(a, b String) Term.List {
	switch cs {
	case Nil:         Nil
	case Cons(c, cs): Cons(c.ReplaceConst(a, b), cs.ReplaceConst(a, b))
	}
}

// Both branches of the if have one constant.
theorem NumConstsIte(c Prop, d Decidable[c], x, y String) Term.NumConsts(Ite(c, d, Term.Const(x), Term.Const(y))) == 1 {
	cases d
	all { rfl }
}

// Mutually recursive theorems, by structural recursion on the group.
theorem (e Term) NumConstsReplaceConst(a, b String) e.ReplaceConst(a, b).NumConsts() == e.NumConsts() {
	cases e {
	case Const(c):   unfold Term.ReplaceConst; exact NumConstsIte(_, _, _, _)
	case App(f, cs): unfold Term.ReplaceConst, Term.NumConsts; exact cs.NumConstsReplaceConst(a, b)
	}
}

theorem (es Term.List) NumConstsReplaceConst(a, b String) es.ReplaceConst(a, b).NumConsts() == es.NumConsts() {
	cases es {
	case Nil: rfl
	case Cons(c, cs):
		unfold Term.List.ReplaceConst, Term.List.NumConsts
		rewrite c.NumConstsReplaceConst(a, b), cs.NumConstsReplaceConst(a, b)
	}
}
