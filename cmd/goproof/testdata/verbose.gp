package verbose

theorem Auto(a, b, c Prop, f a -> b) a -> c {
	auto
}

theorem Simp(a, b Nat, h1 a == b, h2 b == a) a == b + 0 {
	simp h1, h2
}

theorem Omega(x, y Int, h x < y || x > y) x != y + 1 {
	omega
}
