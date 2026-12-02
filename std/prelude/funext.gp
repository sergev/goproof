package prelude

// Function extensionality, from the soundness of quotients (spec §8.7):
// functions that agree everywhere are equal. It is checked after the
// rest of the prelude, once the kernel has added quotients, and is the
// prelude's one theorem that depends on an axiom.
theorem Funext[u, v Level, A Sort(u), B func(x A) Sort(v), f, g func(x A) B(x)](h forall(x A) f(x) == g(x)) f == g {
	eqv := func(f1, g1 func(x A) B(x)) { forall(x A) f1(x) == g1(x) }
	app := func(q Quot(eqv)) {
		func(x A) {
			Quot.Lift(func(k func(x A) B(x)) { k(x) }, func(k1, k2 func(x A) B(x), e eqv(k1, k2)) { e(x) }, q)
		}
	}
	exact CongrArg(app, Quot.Sound[r: eqv](h))
}
