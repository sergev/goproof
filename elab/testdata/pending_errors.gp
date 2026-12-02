// errorcheck

// The automation of M17 not implemented yet; each task removes its lines.

package p

theorem R(a Nat) a == a {
	ring // ERROR "ring is not implemented yet"
}

theorem L(a Nat) a == a {
	linarith // ERROR "linarith is not implemented yet"
}

theorem S(a Nat, h a == 1) a == 1 {
	simp? // ERROR "simp\? is not implemented yet"
}

theorem St(a Nat, h a == 1) a == 1 {
	simp * // ERROR "simp \* is not implemented yet"
}

theorem A(a Nat, h a == 1) a == 1 {
	auto(depth: 3) // ERROR "options of auto are not implemented yet"
}
