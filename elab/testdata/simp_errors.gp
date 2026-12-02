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

// Two rules that undo each other.
theorem loops(a, b Nat, h1 a == b, h2 b == a) a == b + 0 {
	simp only h1, h2 // ERROR "simp: more than 5000 rewrites: a rule may loop"
}

theorem noProgressAt(n Nat, h n == n + 1) False {
	simp at h // ERROR "simp made no progress at h"
}
