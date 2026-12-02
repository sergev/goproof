package p

// simp * and the linear normal form of simp (§7.8).

// Hypotheses that rewrite each other: h2 rewrites b in the target, h1 a.
theorem Star(a, b, c Nat, h1 a == b, h2 b == c) a + 0 == c { simp * }

theorem StarAt(a, b Nat, h1 a == 2, h2 b + a == 5) b == 3 {
	simp * at h2
	exact h2
}

// The normal form: like terms collected, literals added.
theorem Collect(x, y Nat, h x == y) x + 1 + 1 == y + 2 {
	simp
	exact h
}

theorem IntCollect(a, b Int) 2*a + b - a == a + b { simp }

theorem Order(n, m Nat) 1 + m + n + m == n + 2*m + 1 { simp }

// Comparisons cancel common terms.
theorem CancelLt(x, y Nat, h x < y) x + 3 < y + 3 {
	simp
	exact h
}

theorem CancelLe(a, b Int, h a <= b) a + 1 + b <= b + b + 1 {
	simp
	exact h
}

// Commutativity does not loop against the normal form.
theorem Comm(a, b, c Nat, h1 a == b + 1, h2 c == 1 + b) a == c { simp h1, h2, Nat.AddComm }

#axioms Collect
#axioms IntCollect
