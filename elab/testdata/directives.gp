// errorcheck

package p

// Directives (§6.11). Their output is in directives.out.

func double(n Nat) Nat { n + n }

func id[u Level, A Sort(u)](x A) A { x }

type Point struct {
	x, y Nat
}

type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

axiom Choice[u Level, A Sort(u)](h Nonempty[A]) A

theorem Twice(n Nat) double(n) == n + n { exact Eq.Refl[Nat, n+n] }

theorem Sorry() 1 == 2 {
	sorry // WARNING "sorry"
}

func useChoice() Nat { Choice[Nat](Nonempty.Intro[Nat](0)) }

// Unsolved implicit arguments show as metavariables.
#check List.Nil()
#check Eq.Refl()
#check func(x) { x }
#check forall(A) A -> A

#check double
#check id
#check Point.Mk
#check Vec.Cons
#check double(2)
#check 1 + 1 == 2
#check List.Cons[Nat](1, Nil)
#check func(x Nat) { x }
#reduce double(21)
#reduce func(x Nat) { double(x) }
#eval double(21)
#eval 2^100
#eval "héllo"
#eval 'λ'
#eval true
#eval List.Cons[Nat](1, Cons(2, Nil))
#eval Point{1, 2}
#print double
#print Twice
#print Choice
#print Vec
#axioms Twice
#axioms Sorry
#axioms useChoice
#check undefinedName // ERROR "undefined: undefinedName"
#print 1             // ERROR "#print needs the name of a declaration"
#eval True.Intro     // ERROR "cannot evaluate a proof"
#eval Nat            // ERROR "cannot evaluate a type"
#unknown             // ERROR "unknown directive #unknown"
