package p

// Inductive types and structures (§6.7.2, §6.7.3).

type Color inductive {
	Red
	Green
}

type List[A Type] inductive {
	Nil
	Cons(head A, tail List[A])
}

type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](Nat.Zero)
	Cons(x A, xs Vec[A](n)) : Vec[A](Nat.Succ(n))
}

type Even inductive(n Nat) Prop {
	Zero            : Even(Nat.Zero)
	Step(h Even(n)) : Even(Nat.Succ(Nat.Succ(n)))
}

// A universe-polymorphic type, and one in a given universe.
type Box[u Level, A Sort(u)] inductive {
	Mk(x A)
}

type Big inductive Type(1) {
	Mk(t Type)
}

// A type whose universe is inferred from a field.
type Wrap inductive {
	Mk(t Type)
}

// Mutual inductive types.
type Tree[A Type] inductive {
	Node(label A, children Forest[A])
}

type Forest[A Type] inductive {
	Nil
	Cons(t Tree[A], rest Forest[A])
}

// An infinitely branching type.
type Ord inductive {
	Zero
	Lim(f func(Nat) Ord)
}

// Structures, with dependent and proof fields.
type Point struct {
	x, y Nat
}

type Pos struct {
	n Nat
	h Even(n)
}

type Sigma[A Type, B func(A) Type] struct {
	fst A
	snd B(fst)
}

type Both[a, b Prop] struct Prop {
	left  a
	right b
}

// Using them.
func origin() Point { Point.Mk(Nat.Zero, Nat.Zero) }

func one() Vec[Nat](Nat.Succ(Nat.Zero)) {
	Vec.Cons[Nat, Nat.Zero](Nat.Zero, Vec.Nil[Nat])
}

theorem EvenTwo() Even(Nat.Succ(Nat.Succ(Nat.Zero))) {
	exact Even.Step[Nat.Zero](Even.Zero)
}

func len[A Type](xs List[A]) Nat {
	List.Rec[A, func(xs List[A]) { Nat }](Nat.Zero, func(h A, t List[A], n Nat) { Nat.Succ(n) }, xs)
}

theorem LenNil() len[Nat](List.Nil[Nat]) == Nat.Zero {
	exact Eq.Refl[Nat, Nat.Zero]
}

func boxed() Box[Nat] { Box.Mk[Nat](Nat.Zero) }

func wrapped() Wrap { Wrap.Mk(Nat) }

// Indices may be unnamed.
type Ev inductive(Nat) Prop {
	Zero                 : Ev(0)
	Step[n Nat](h Ev(n)) : Ev(n + 2)
}

theorem ev2() Ev(2) { exact Ev.Step(Ev.Zero) }
