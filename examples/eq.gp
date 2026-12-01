package examples

var [A, B Type]
var [a, b, c A]

theorem EqSymm(h a == b) b == a {
    rewrite h
}

theorem EqTrans(h1 a == b, h2 b == c) a == c {
    rewrite h1, h2
}

theorem CongrArg(f func(A) B, h a == b) f(a) == f(b) {
    rewrite h
}

// Case analysis on an equation substitutes one side for the other.
theorem EqSubst(p func(A) Prop, h a == b, ha p(a)) p(b) {
    cases h
    exact ha
}

// A theorem with a receiver: h.Symm() proves b == a.
theorem (h a == b) Symm() b == a {
    exact EqSymm(h)
}

theorem UseSymm(h a == b) b == a {
    exact h.Symm()
}

// Proof irrelevance holds definitionally.
theorem ProofIrrel(p Prop, h1, h2 p) h1 == h2 {
    rfl
}

// Universe polymorphism: id works in every universe, including Prop.
func id[u Level, T Sort(u)](x T) T {
    x
}

#check id(3)        // Nat
#check id(Nat)      // Type
#check Type         // Type(1)
