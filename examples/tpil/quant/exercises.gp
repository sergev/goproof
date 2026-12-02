// Theorem Proving in Lean 4, "Quantifiers and Equality", exercises.
package quant

import "std/classical"

var [A Type, p, q func(A) Prop, r Prop]

// Exercise 1.

theorem ExAllAnd() (forall(x A) p(x) && q(x)) <-> (forall(x A) p(x)) && (forall(x A) q(x)) {
	constructor
	{ intro h; exact {func(x A) { h(x).left }, func(x A) { h(x).right }} }
	{ intro {hp, hq}, x; exact {hp(x), hq(x)} }
}

theorem ExAllImp() (forall(x A) p(x) -> q(x)) -> (forall(x A) p(x)) -> forall(x A) q(x) {
	intro h, hp, x
	exact h(x, hp(x))
}

// The converse fails: p and q may each hold for some x only.
theorem ExAllOr() (forall(x A) p(x)) || (forall(x A) q(x)) -> forall(x A) p(x) || q(x) {
	intro h, x
	cases h {
	case Inl(hp): left; exact hp(x)
	case Inr(hq): right; exact hq(x)
	}
}

// Exercise 2.

theorem ExAllConst(a A) (forall(x A) r) <-> r {
	constructor
	{ intro h; exact h(a) }
	{ intro hr, _; exact hr }
}

theorem ExAllOrConst() (forall(x A) p(x) || r) <-> (forall(x A) p(x)) || r {
	constructor
	{
		intro h
		cases classical.Em(r) {
		case Inl(hr): right; exact hr
		case Inr(hnr):
			left
			intro x
			cases h(x) {
			case Inl(hp): exact hp
			case Inr(hr): contradiction
			}
		}
	}
	{
		intro h, x
		cases h {
		case Inl(hp): left; exact hp(x)
		case Inr(hr): right; exact hr
		}
	}
}

theorem ExAllImpConst() (forall(x A) r -> p(x)) <-> (r -> forall(x A) p(x)) {
	constructor
	{ intro h, hr, x; exact h(x, hr) }
	{ intro h, x, hr; exact h(hr, x) }
}

// Exercise 3: the barber paradox.
theorem Barber[Men Type](barber Men, shaves func(Men, Men) Prop, h forall(x Men) shaves(barber, x) <-> !shaves(x, x)) False {
	hb := h(barber)
	hns := func(hs shaves(barber, barber)) { hb.mp(hs, hs) }
	exact hns(hb.mpr(hns))
}

// Exercise 4: statements, without proofs.

func Even(n Nat) Prop { exists(k Nat) n == 2 * k }

func Prime(n Nat) Prop {
	n >= 2 && forall(m Nat) (exists(k Nat) m * k == n) -> m == 1 || m == n
}

func InfinitelyManyPrimes() Prop { forall(n Nat) exists(p Nat) p > n && Prime(p) }

func FermatPrime(n Nat) Prop { Prime(n) && exists(k Nat) n == 2^(2^k)+1 }

func InfinitelyManyFermatPrimes() Prop {
	forall(n Nat) exists(p Nat) p > n && FermatPrime(p)
}

func GoldbachConjecture() Prop {
	forall(n Nat) n > 2 -> Even(n) -> exists(p, q Nat) Prime(p) && Prime(q) && n == p+q
}

func GoldbachWeakConjecture() Prop {
	forall(n Nat) n > 5 -> !Even(n) -> exists(p, q, r Nat) Prime(p) && Prime(q) && Prime(r) && n == p+q+r
}

func FermatLastTheorem() Prop {
	forall(n Nat) n > 2 -> forall(a, b, c Nat) a > 0 -> b > 0 -> c > 0 -> a^n+b^n != c^n
}

// Exercise 5: the identities of the section on the existential quantifier.

theorem ExExistsConst() (exists(x A) r) -> r {
	intro {_, hr}
	exact hr
}

theorem ExConstExists(a A) r -> exists(x A) r {
	intro hr
	exact {a, hr}
}

theorem ExExistsAnd() (exists(x A) p(x) && r) <-> (exists(x A) p(x)) && r {
	constructor
	{ intro {x, hp, hr}; exact {{x, hp}, hr} }
	{ intro {{x, hp}, hr}; exact {x, hp, hr} }
}

theorem ExExistsOr() (exists(x A) p(x) || q(x)) <-> (exists(x A) p(x)) || (exists(x A) q(x)) {
	constructor
	{
		intro {a, h}
		cases h {
		case Inl(hp): left; exact {a, hp}
		case Inr(hq): right; exact {a, hq}
		}
	}
	{
		intro h
		cases h {
		case Inl(he): a, hp := he; exact {a, Or.Inl(hp)}
		case Inr(he): a, hq := he; exact {a, Or.Inr(hq)}
		}
	}
}

theorem ExAllNotExists() (forall(x A) p(x)) <-> !(exists(x A) !p(x)) {
	constructor
	{ intro h, {x, hnp}; exact hnp(h(x)) }
	{
		intro h, x
		exact classical.ByContradiction(func(hnp !p(x)) { h({x, hnp}) })
	}
}

theorem ExExistsNotAll() (exists(x A) p(x)) <-> !(forall(x A) !p(x)) {
	constructor
	{ intro {x, hp}, h; exact h(x, hp) }
	{ intro h; exact ExistsOfNotAllNot(h) }
}

theorem ExNotExists() (!exists(x A) p(x)) <-> (forall(x A) !p(x)) {
	constructor
	{ intro h, x, hp; exact h({x, hp}) }
	{ intro h, {x, hp}; exact h(x, hp) }
}

theorem ExNotAll() (!forall(x A) p(x)) <-> (exists(x A) !p(x)) {
	constructor
	{
		intro h
		exact classical.ByContradiction(
			func(hne !exists(x A) !p(x)) {
				h(func(x A) { classical.ByContradiction(func(hnp !p(x)) { hne({x, hnp}) }) })
			},
		)
	}
	{ intro {x, hnp}, h; exact hnp(h(x)) }
}

theorem ExAllImpConstR() (forall(x A) p(x) -> r) <-> (exists(x A) p(x)) -> r {
	constructor
	{ intro h, {x, hp}; exact h(x, hp) }
	{ intro h, x, hp; exact h({x, hp}) }
}

// The book's worked solution, with the case on forall p first.
theorem ExExistsImpConst(a A) (exists(x A) p(x) -> r) <-> (forall(x A) p(x)) -> r {
	constructor
	{ intro {b, hb}, h; exact hb(h(b)) }
	{
		intro h1
		cases classical.Em(forall(x A) p(x)) {
		case Inl(hap): exact {a, func(_ p(a)) { h1(hap) }}
		case Inr(hnap):
			exact classical.ByContradiction(
				func(hnex !exists(x A) p(x) -> r) {
					hnap(
						func(x A) {
							classical.ByContradiction(
								func(hnp !p(x)) {
									hnex({x, func(hp p(x)) { switch hnp(hp) {} }})
								},
							)
						},
					)
				},
			)
		}
	}
}

theorem ExExistsConstImp(a A) (exists(x A) r -> p(x)) <-> (r -> exists(x A) p(x)) {
	constructor
	{ intro {x, h}, hr; exact {x, h(hr)} }
	{
		intro h
		cases classical.Em(r) {
		case Inl(hr):
			x, hp := h(hr)
			exact {x, func(_ r) { hp }}
		case Inr(hnr): exact {a, func(hr r) { switch hnr(hr) {} }}
		}
	}
}
