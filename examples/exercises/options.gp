package exercises

import "std/option"

// Division that fails on zero.
func safeDiv(a, b Nat) option.Option[Nat] {
	switch b {
	case Zero:    None
	case Succ(_): Some(a / b)
	}
}

theorem SafeDivZero(a Nat) safeDiv(a, 0) == option.Option.None { rfl }

theorem SafeDivSome(a, b Nat, h 0 < b) safeDiv(a, b).IsSome() == true {
	cases b {
	case Zero:    exfalso; omega
	case Succ(k): rfl
	}
}

// Mapping twice is mapping the composition; mapping keeps IsSome.
theorem MapTwice(o option.Option[Nat]) o.Map(func(n Nat) { n + 1 }).Map(func(n Nat) { n * 2 }) == o.Map(func(n Nat) { (n + 1) * 2 }) { simp }

theorem MapIsSome(o option.Option[Nat]) o.Map(func(n Nat) { n + 1 }).IsSome() == o.IsSome() { simp }

// Bind with Some is the identity, and a default survives None.
theorem BindSome(o option.Option[Nat]) o.Bind(option.Option.Some) == o { simp }

theorem GetDNone(d Nat) option.Option.None.Map(func(n Nat) { n + 1 }).GetD(d) == d { simp }

// Options of a type with decidable equality have it.
theorem SomeNeNone() option.Option.Some(1) != option.Option.None && option.Option.Some(2) == option.Option.Some(1+1) { decide }
