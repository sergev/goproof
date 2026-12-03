// errorcheck

package p

// §6.10: the left side of a @simp theorem may not be a parameter.
@simp // ERROR "@simp anything: its left side is a parameter"
theorem anything(p Prop, h p) p { exact h }

// §7.8: simp that changes nothing.
theorem noProgress(n, m Nat) n == m + 1 {
	simp // ERROR "simp made no progress"
}

// §7.8: rules that undo each other.
theorem loops(a, b Nat, h1 a == b, h2 b == a) a == b + 0 {
	simp only h1, h2 // ERROR "simp: more than 5000 rewrites"
}

// §7.8: decide on a false proposition, and on one that does not compute.
theorem decideFalse() 3 < 2 {
	decide // ERROR "decide: 3 < 2 is false"
}

theorem decideOpen(k Nat) k < k + 1 {
	decide // ERROR "does not evaluate: it depends on k"
}

// §7.8: omega on a false goal, and on a nonlinear one.
theorem omegaFalse(a Nat) a < a {
	omega // ERROR "omega could not prove the goal"
}

theorem omegaNonlinear(x, y Int, h x * y == 1) x == 1 || x == -1 {
	omega // ERROR "omega could not prove the goal"
}

// §7.8: auto without a proof.
theorem autoFails(a, b Prop, h a) b {
	auto // ERROR "auto could not prove the goal"
}

// §7.8: saturate and its rules.
axiom Pt() Type

axiom (p Pt) Lit() Prop

@forward // ERROR "conclusion of a rule may not be exists"
axiom Spread(p Pt, h p.Lit()) exists(q Pt) q.Lit()

theorem Dark(a, b Pt, h a.Lit()) b.Lit() {
	saturate // ERROR "saturate could not prove"
}
