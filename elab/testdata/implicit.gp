package p

// Implicit arguments left to inference (M5).

func id[u Level, A Sort(u)](x A) A { x }

func three() Nat { id(3) }

func xs() List[Nat] { List.Cons(1, List.Cons(2, Nil)) }

func ys() List[Nat] { Cons(1, Nil) }

// Positional holes and keyed arguments leave the rest to inference.
func zs() List[Nat] { List.Cons[_](1, Nil) }

theorem Symm[u Level, A Sort(u), a, b A](h a == b) b == a {
	exact Eq.Rec[motive: func(x A, _ a == x) { x == a }](Refl, h)
}

theorem SymmUse(n Nat, h n == 0) 0 == n { exact Symm(h) }

theorem Refl0() 0 == 0 { exact Refl }

theorem AndComm(a, b Prop, h a && b) b && a { exact And{h.right, h.left} }

theorem OrComm(a, b Prop, h a || b) b || a {
	exact Or.Rec[motive: func(_ a || b) { b || a }](func(ha a) { Inr(ha) }, func(hb b) { Inl(hb) }, h)
}

// The type of == comes from either operand.
theorem NilEq() Nil == List.Nil[Nat] { exact Refl }

type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

func pair[A Type](x, y A) Vec[A](2) { Vec.Cons(x, Vec.Cons(y, Nil)) }

#print three
#print xs
#print ys
#print zs
#print Symm
#print SymmUse
#print pair
#eval xs
#check id(Nat)
#check pair(1, 2)

// Parameter types inferred.
theorem AddZero() forall(n) n + 0 == n { exact func(n) { Refl } }

theorem Exists1() exists(x) x == 1 { exact {1, Refl} }

func twice(f func(Nat) Nat) Nat -> Nat { func(x) { f(f(x)) } }

#check forall(xs) List.Cons(1, xs) == xs
#check func(x) { x + 1 }
#print AddZero
