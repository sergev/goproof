package p

// clear, rename, specialize, and generalize (§7.4).

theorem Clear(a, b Prop, ha a, hb b) a {
	clear hb, b
	exact ha
}

// A let can be cleared when nothing uses it.
theorem ClearLet(n Nat) n == n {
	k := n + 1
	clear k
	rfl
}

theorem Rename(a Prop, h a) a {
	rename h as ha
	exact ha
}

// Renaming a variable renames it in what depends on it.
theorem RenameDep(n Nat, h n > 0) n > 0 {
	rename n as m
	show m > 0
	exact h
}

theorem Specialize(p func(Nat) Prop, h forall(n Nat) p(n)) p(3) {
	specialize h(3)
	exact h
}

// Implicit arguments are inferred.
theorem SpecializeImplicit(h forall[A Type](x A) x == x) 1 == 1 {
	specialize h(1)
	exact h
}

theorem SpecializeImp(a, b Prop, ha a, f a -> b) b {
	specialize f(ha)
	exact f
}

theorem Generalize(f func(Nat) Nat, h forall(k Nat) f(k) >= k, n Nat) f(n + 1) >= n + 1 {
	generalize n + 1 == m
	exact h(m)
}

theorem GeneralizeAs(n Nat) n + 1 > n {
	generalize n + 1 == m as hm
	omega
}

func double(n Nat) Nat { n + n }

// Every occurrence is replaced.
theorem GeneralizeAll(n Nat) double(n) == double(n) {
	generalize double(n) == d
	show d == d
	rfl
}

// A let keeps its value when renamed.
theorem RenameLet(n Nat) n + 1 == n + 1 {
	k := n + 1
	rename k as j
	show j == n + 1
	rfl
}
