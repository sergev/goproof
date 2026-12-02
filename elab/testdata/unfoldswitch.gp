package p

// unfold and simp on a function whose body switches on a term that is
// not a variable: its equation keeps the switch (§8.6).
func keep(xs List[Nat], p func(Nat) Bool) List[Nat] {
	switch xs {
	case Nil: List.Nil
	case Cons(x, r):
		switch p(x) {
		case true:  List.Cons(x, keep(r, p))
		case false: keep(r, p)
		}
	}
}

theorem KeepTrue(p func(Nat) Bool, x Nat, r List[Nat], h p(x) == true) keep(List.Cons(x, r), p) == List.Cons(x, keep(r, p)) {
	unfold keep
	rewrite h
}

theorem KeepFalse(p func(Nat) Bool, x Nat, r List[Nat], h p(x) == false) keep(List.Cons(x, r), p) == keep(r, p) {
	simp keep, h
}

// decide unfolds a definition to find a decidable proposition.
type Pred struct {
	holds func(Nat) Prop
}

func (s Pred) Has(n Nat) Prop { s.holds(n) }

func evens() Pred { Pred{func(n Nat) { n % 2 == 0 }} }

theorem FourEven() evens().Has(4) { decide }

theorem ThreeOdd() !evens().Has(3) { decide }
