package p

// The checker behind omega (§7.8), with hand-written certificates.

#axioms CheckSound

// x >= 1 and x <= 0: their sum is -1 >= 0.
theorem direct(x Int, h1 NonNeg(x - 1), h2 NonNeg(-x)) False {
	exact CheckSound(
		List.Cons(Step.Comb(0, 1, 1, 1), List.Nil),
		List.Cons(Term.Minus(Term.Atom(0), Term.Lit(1)).Linear(), List.Cons(Term.Opp(Term.Atom(0)).Linear(), List.Nil)),
		List.Cons(x, List.Nil),
		Eq.Refl,
		And.Mk(Term.Minus(Term.Atom(0), Term.Lit(1)).LinearFact(List.Cons(x, List.Nil), h1), And.Mk(Term.Opp(Term.Atom(0)).LinearFact(List.Cons(x, List.Nil), h2), True.Intro)),
	)
}

// 2x - 1 >= 0 and 1 - 2x >= 0: no integer x, by tightening both.
theorem tight(x Int, h1 NonNeg(2*x - 1), h2 NonNeg(1 - 2*x)) False {
	exact CheckSound(
		List.Cons(Step.Tight(0, 2, -1, List.Cons(1, List.Nil)), List.Cons(Step.Tight(2, 2, 0, List.Cons(-1, List.Nil)), List.Cons(Step.Comb(0, 1, 1, 1), List.Nil))),
		List.Cons(Term.Minus(Term.Times(2, Term.Atom(0)), Term.Lit(1)).Linear(), List.Cons(Term.Minus(Term.Lit(1), Term.Times(2, Term.Atom(0))).Linear(), List.Nil)),
		List.Cons(x, List.Nil),
		Eq.Refl,
		And.Mk(Term.Minus(Term.Times(2, Term.Atom(0)), Term.Lit(1)).LinearFact(List.Cons(x, List.Nil), h1), And.Mk(Term.Minus(Term.Lit(1), Term.Times(2, Term.Atom(0))).LinearFact(List.Cons(x, List.Nil), h2), True.Intro)),
	)
}

// A certificate that does not check.
#eval Check(List.Cons(Lin{1, List.Nil}, List.Nil), List.Nil)
