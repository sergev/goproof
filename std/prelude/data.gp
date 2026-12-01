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

// A type with one element, in any universe. Below uses it (spec §8.4).
type PUnit[u Level] struct Sort(u) {
}

// Pairs of types in any universe, propositions included. Below uses them.
type PProd[u, v Level, A Sort(u), B Sort(v)] struct Sort(max(max(1, u), v)) {
	fst A
	snd B
}

// The integers: OfNat(n) is n, and NegSucc(n) is -(n + 1). Until
// operators and numerals dispatch through interfaces (M10), arithmetic
// on integers is written with the functions below.
type Int inductive {
	OfNat(n Nat)
	NegSucc(n Nat)
}

// -OfNat(n).
func NegOfNat(n Nat) Int {
	switch n {
	case Zero:    Int.OfNat(0)
	case Succ(k): Int.NegSucc(k)
	}
}

func (a Int) Neg() Int {
	switch a {
	case OfNat(n):   NegOfNat(n)
	case NegSucc(n): Int.OfNat(n + 1)
	}
}

// m - n, as an integer.
func SubNatNat(m, n Nat) Int {
	switch n - m {
	case Zero:    Int.OfNat(m - n)
	case Succ(k): Int.NegSucc(k)
	}
}

func (a Int) Add(b Int) Int {
	switch a, b {
	case OfNat(m), OfNat(n):     Int.OfNat(m + n)
	case OfNat(m), NegSucc(n):   SubNatNat(m, n+1)
	case NegSucc(m), OfNat(n):   SubNatNat(n, m+1)
	case NegSucc(m), NegSucc(n): Int.NegSucc(m + n + 1)
	}
}

func (a Int) Sub(b Int) Int { a.Add(b.Neg()) }

func (a Int) Mul(b Int) Int {
	switch a, b {
	case OfNat(m), OfNat(n):     Int.OfNat(m * n)
	case OfNat(m), NegSucc(n):   NegOfNat(m * (n + 1))
	case NegSucc(m), OfNat(n):   NegOfNat((m + 1) * n)
	case NegSucc(m), NegSucc(n): Int.OfNat((m + 1) * (n + 1))
	}
}
