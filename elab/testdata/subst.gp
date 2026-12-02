package p

// subst and injection (§7.4).

// h : t == v: v is replaced by t.
theorem SubstRight(a, b Nat, h a + 1 == b) b > a {
	subst h
	omega
}

// h : v == t: v is replaced by t.
theorem SubstLeft(a, b Nat, h a == b + 1) a > b {
	subst h
	omega
}

// By the variable.
theorem SubstVar(a, b Nat, h a == b + 1) a > b {
	subst a
	omega
}

// Hypotheses about the variable follow it.
theorem SubstDep(a, b Nat, h a == b, ha a > 3) b > 3 {
	subst h
	exact ha
}

theorem SubstDepLeft(a, b Nat, h b == a, ha a > 3) b > 3 {
	subst h
	exact ha
}

// The target may mention the equation when it is t == v.
theorem SubstProof(A Type, a, b A, h a == b) Eq.Trans(h, Eq.Refl[a: b]) == h {
	subst h
	rfl
}

theorem Injection(m, n Nat, h Nat.Succ(m) == Nat.Succ(n)) m == n {
	injection h as hmn
	exact hmn
}

theorem InjectionNested(m, n, k Nat, h Nat.Succ(Nat.Succ(m)) == Nat.Succ(Nat.Succ(n))) n + k == m + k {
	injection h as h1
	injection h1 as h2
	subst h2
	rfl
}

// Several fields; trivial equations are dropped.
theorem InjectionList(x, y Nat, s List[Nat], h List.Cons(x, s) == List.Cons(y, s)) x == y {
	injection h as hxy
	exact hxy
}

// Default names.
theorem InjectionNames(x, y Nat, s, t List[Nat], h List.Cons(x, s) == List.Cons(y, t)) s == t {
	injection h
	exact h''
}

// Different constructors close the goal.
theorem InjectionDistinct(x Nat, s List[Nat], h List.Cons(x, s) == List.Nil) False {
	injection h
}

// Literals are constructors too.
theorem InjectionLit(n Nat, h n + 1 == 5) n == 4 {
	injection h as h4
	exact h4
}

// A side that reduces to a variable: the projection of a constructor.
type pos struct {
	val Nat
	ok  0 < val
}

theorem ProjSubst(a, b Nat, ha 0 < a, hb 0 < b, h pos.Mk(a, ha).val == pos.Mk(b, hb).val) pos.Mk(a, ha) == pos.Mk(b, hb) {
	subst h
	rfl
}
