// errorcheck

package p

// simp (§7.8).
theorem noProgress(n Nat) n == n + 1 {
	simp // ERROR "simp made no progress"
}

// No rewriting under binders.
theorem underBinder() forall(x Nat) x + 0 == x {
	simp // ERROR "simp made no progress"
}

theorem loops(a, b Nat, h forall(x, y Nat) x + y == y + x) a + b == b + a {
	simp only h // ERROR "simp: more than 5000 rewrites: a rule may loop"
}
