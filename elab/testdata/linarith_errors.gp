// errorcheck

package p

theorem notLinear[K LinearOrderedField](x, y K, h x < y) x < 0 {
	linarith // ERROR "linarith could not prove the goal from the facts: 0 < y - x, 0 <= x - 0"
}

theorem noField(x, y Nat, h x < y) x < y + 1 {
	linarith // ERROR "linarith: no comparison in a linearly ordered field"
}
