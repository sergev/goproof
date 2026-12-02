package p

// Locations: at h, |-, and at * (§7.8).

func double(n Nat) Nat { n + n }

theorem SimpTarget(n Nat, h n + 0 == 5) n + 0 == 5 {
	simp at h, |-
	exact h
}

theorem SimpAll(a, b Nat, h1 a + 0 == b, h2 b * 1 == 3) a + 0 == 3 {
	simp at *
	omega
}

// at * skips what it cannot change: here n.
theorem RewriteAll(n, m Nat, h n == m, h1 n > 2, h2 n < 5) m > 2 && m < 5 {
	rewrite h at *
	exact And.Mk(h1, h2)
}

theorem UnfoldAll(n Nat, h double(n) == 4) double(n) == n + n {
	unfold double at *
	rfl
}

theorem UnfoldBoth(n Nat, h double(n) == 4) double(n) == 4 {
	unfold double at h, |-
	exact h
}

// simp at * may close the goal from a hypothesis.
theorem SimpCloses(n Nat, h n + 1 == 0) False {
	simp at *
}

// A hypothesis about another: at * rewrites what it can.
theorem RewriteDep(n, m Nat, h n == m, h1 n > 2, h2 h1 == h1) m > 2 {
	rewrite h at *
	exact h1
}
