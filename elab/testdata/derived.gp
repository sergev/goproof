package p

// The derived constants of inductive types (spec §8.4).

type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

// A mutual group: the constants of each type take the motives of both.
type Tree[A Type] inductive {
	Node(label A, children Forest[A])
}

type Forest[A Type] inductive {
	Nil
	Cons(t Tree[A], rest Forest[A])
}

// A reflexive type: Below is at least in the type's universe.
type Ord inductive {
	Zero
	Lim(f func(Nat) Ord)
}

// Types in Prop get only CasesOn.
type Even inductive(n Nat) Prop {
	Zero           : Even(0)
	Succ(h Odd(n)) : Even(n + 1)
}

type Odd inductive(n Nat) Prop {
	Succ(h Even(n)) : Odd(n + 1)
}

type Point struct {
	x, y Nat
}

#check Nat.CasesOn
#check Nat.Below
#check Nat.BRecOn
#check Nat.NoConfusionType
#check Nat.NoConfusion
#check Bool.CasesOn
#check List.CasesOn
#check List.BRecOn
#check Vec.CasesOn
#check Vec.Below
#check Vec.BRecOn
#check Vec.NoConfusionType
#check Vec.NoConfusion
#check Tree.BRecOn
#check Forest.Below
#check Ord.Below
#check Eq.CasesOn
#check And.CasesOn
#check Or.CasesOn
#check Even.CasesOn
#check Point.NoConfusionType
#print Nat.Below

#reduce Nat.Below[motive: func(n Nat) { Nat }](2)
#reduce Nat.CasesOn[motive: func(n Nat) { Nat }](5, 0, func(k Nat) { k })
#reduce Nat.NoConfusionType(False, 0, 2)
#reduce Nat.NoConfusionType(False, 1, 2)
#reduce Point.NoConfusionType(False, {1, 2}, {1, 3})
#reduce Sigma.NoConfusionType(False, Sigma.Mk[B: func(n Nat) { Nat }](1, 2), Sigma.Mk[B: func(n Nat) { Nat }](1, 3))
#axioms Nat.NoConfusion

// Course-of-values recursion: fib(n + 2) uses the results for n + 1 and n,
// which BRecOn passes in Below.
func fibF(n Nat, f Nat.Below[motive: func(n Nat) { Nat }](n)) Nat {
	Nat.CasesOn[motive: func(n Nat) { Nat.Below[motive: func(n Nat) { Nat }](n) -> Nat }](
		n,
		func(f Nat.Below[motive: func(n Nat) { Nat }](0)) { 0 },
		func(k Nat) {
			func(f Nat.Below[motive: func(n Nat) { Nat }](k + 1)) {
				Nat.CasesOn[motive: func(k Nat) { Nat.Below[motive: func(n Nat) { Nat }](k + 1) -> Nat }](
					k,
					func(f Nat.Below[motive: func(n Nat) { Nat }](1)) { 1 },
					func(j Nat) {
						func(f Nat.Below[motive: func(n Nat) { Nat }](j + 2)) { f.fst.fst + f.fst.snd.fst.fst }
					},
				)(f)
			}
		},
	)(f)
}

func fib(n Nat) Nat { Nat.BRecOn[motive: func(n Nat) { Nat }](n, fibF) }

#eval fib(10)

// No confusion: Zero is not Succ(n).
theorem ZeroNeSucc(n Nat, h Nat.Zero == Nat.Succ(n)) False { exact Nat.NoConfusion(h) }

// Succ is injective.
theorem SuccInj(m, n Nat, h Nat.Succ(m) == Nat.Succ(n)) m == n {
	exact Nat.NoConfusion(h, func(e m == n) { e })
}
