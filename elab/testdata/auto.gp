package p

// auto (§7.8).

var [a, b, c Prop]

// Propositional logic.
theorem both(ha a, hb b) a && b { auto }

theorem swap() a && b -> b && a { auto }

theorem chain(f a -> b, g b -> c) a -> c { auto }

theorem orSwap(h a || b) b || a {
	cases h
	all { auto }
}

theorem iff(h a) a <-> a { auto }

// A listed lemma, and destructuring an existential.
theorem witness[A Type](p func(x A) Prop, x A, h p(x)) exists(y A) p(y) { auto Exists.Intro }

theorem fromExists[A Type](p, q func(x A) Prop, h exists(y A) p(y) && q(y)) exists(y A) q(y) { auto Exists.Intro }

// Logic mixed with arithmetic, by decide and omega.
theorem arith(n Nat, h n > 3) n > 2 && (n == 0 -> False) { auto }

theorem closed() 2 + 2 == 4 && 3 < 5 { auto }
