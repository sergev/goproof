package p

// Destructuring (§5.10): several names with one value take it apart.

func sum(p Prod[Nat, Nat]) Nat {
	a, b := p
	a + b
}

// The last name takes the rest, nested as in anonymous constructors.
func sum3(p Prod[Nat, Prod[Nat, Nat]]) Nat {
	a, b, c := p
	a + b + c
}

func first(s Sigma[Nat, func(n Nat) { Nat }]) Nat {
	k, _ := s
	k
}

// Later definitions see the names.
func sumSquare(p Prod[Nat, Nat]) Nat {
	a, b := p
	s := a + b
	s * s
}

// Proofs may be taken apart into proofs.
theorem AndComm(p, q Prop, h p && q) q && p {
	exact func(u Nat) q && p {
		l, r := h
		{r, l}
	}(0)
}

theorem ExSwap(P func(a, b Nat) Prop, h exists(a Nat) exists(b Nat) P(a, b)) exists(b Nat) exists(a Nat) P(a, b) {
	exact func(u Nat) exists(b Nat) exists(a Nat) P(a, b) {
		a, b, hab := h
		Exists.Intro(b, Exists.Intro(a, hab))
	}(0)
}

#reduce sum({3, 4})
#reduce sum3({1, {2, 3}})
#reduce first({5, 1})
#reduce sumSquare({1, 2})
