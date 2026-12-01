package prelude

// Boolean operations. Logical operators build propositions (spec §5.7).
func not(b Bool) Bool { Bool.Rec[motive: func(b Bool) { Bool }](Bool.true, Bool.false, b) }

func and(a, b Bool) Bool { Bool.Rec[motive: func(c Bool) { Bool }](Bool.false, b, a) }

func or(a, b Bool) Bool { Bool.Rec[motive: func(c Bool) { Bool }](b, Bool.true, a) }

// Lists.
type List[u Level, A Type(u)] inductive {
	Nil
	Cons(head A, tail List[A])
}

// Characters, by their code points.
type Char inductive {
	OfNat(val Nat)
}

// Strings: string literals are lists of characters (spec §8.3).
type String struct {
	data List[Char]
}

// Pairs.
type Prod[u, v Level, A Type(u), B Type(v)] struct {
	fst A
	snd B
}

// Dependent pairs.
type Sigma[u, v Level, A Type(u), B func(A) Type(v)] struct {
	fst A
	snd B(fst)
}

// A type moved to a higher universe.
type ULift[v, u Level, A Type(u)] struct Type(max(u, v)) {
	down A
}
