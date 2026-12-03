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

// M17: a chain that needs depth 8.
theorem Chain(p1, p2, p3, p4, p5, p6, p7 Prop, h1 p1 -> p2, h2 p2 -> p3, h3 p3 -> p4, h4 p4 -> p5, h5 p5 -> p6, h6 p6 -> p7, hp p1) p7 {
	auto(depth: 8)
}

// Hints: an @auto theorem, and the constructors of an @auto type.
@auto
type Even inductive(n Nat) Prop {
	Zero : Even(0)
	Step(n Nat, h Even(n)) : Even(n + 2)
}

theorem EvenFour() Even(4) { auto }

// simp inside the search, when nothing else closes a goal.
func double(n Nat) Nat { n + n }

theorem BySimp(n Nat, q Prop, hq q) q && double(n) + 0 == n + n { auto double }

// Equations and inequations, in either order.
theorem NeFlip[A Type](x, y A, h x != y) y != x { auto }

theorem EqFlip[A Type](x, y A, h x == y) y == x { auto }
