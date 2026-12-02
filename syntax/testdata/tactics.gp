package tactics

theorem T(n Nat) P(n) {
	intro x, {y, hy}
	h := Lemma(x)
	var h2 P = proof { exact h }
	rewrite h, <-h2 at h3
	unfold f, List.append at h
	simp only add at h; decide; omega; auto; auto f, g
	exists 1, h
	cases h {
	case Inl(a): exact a
	default:     sorry
	}
	induction n generalizing m {
	case Zero:
		rfl
	case Succ(k, ih): apply ih
	}
	calc {
		a == b : h
		_ == c : g
	}
	try { rfl } else try { assumption } else { contradiction }
	for { constructor }
	if h := x <= y { exact h } else if x == y { rfl } else { omega }
	if Point{x, y} == p { rfl } else { exfalso }
	all { left; right; exfalso; revert x, h; show P }
}

// Composite literals in the scrutinee of cases.
theorem litCases(x Nat) P {
	cases List[Nat]{x} {
	case Cons(y, t): assumption
	default: assumption
	}
	cases Point{x, x}
	cases h {}
}

// The tactics of M14 (§7.4, §7.5) and locations (§7.8).
theorem m14(x Nat) P {
	clear h1, h2
	rename x as y
	specialize h(3, y)
	generalize f(y) + 1 == z as hz
	subst hz
	injection h as h1, h2
	funext a, b
	trace
	simp at *
	rewrite h at h2, |-
	unfold f at |-
	induction n using StrongRec[motive: P] generalizing m {
	case step(n, ih): omega
	}
}

// The automation of M17 (§7.8).
theorem A(x Nat) P {
	simp? only *, f at h
	ring; linarith; linarith h1, h2
	auto(depth: 8) f, g
}
