// errorcheck

package p

theorem unprovable(a, b Prop, h a) b {
	auto // ERROR "auto could not prove the goal \(depth 5\)"
}
