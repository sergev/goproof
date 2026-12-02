// errorcheck

package p

theorem unprovable(a, b Prop, h a) b {
	auto // ERROR "auto could not prove the goal \(depth 5\)"
}

theorem tooDeep(p Prop, h p) p {
	auto(depth: 30) // ERROR "auto: depth must be a literal from 1 to 20"
}

theorem notThatDeep(a, b, c, d, e, f, g Prop, h1 a -> b, h2 b -> c, h3 c -> d, h4 d -> e, h5 e -> f, h6 f -> g, ha a) g {
	auto(depth: 4) // ERROR "auto could not prove the goal \(depth 4\)"
}
