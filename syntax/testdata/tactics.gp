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
