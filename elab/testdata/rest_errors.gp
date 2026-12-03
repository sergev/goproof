// errorcheck

package p

axiom Pt() Type

axiom Q(x Pt) Prop

axiom Mk(a, b Pt, h a != b) exists(c Pt) Q(c)

theorem NoProof(a, b Pt) exists(c Pt) Q(c) {
	exact Mk(a, b, ...) // ERROR "cannot prove a != b, the argument h of Mk, from the hypotheses"
}

axiom Pick(a Pt, b Pt) Q(a)

theorem NotInferred(a Pt) Q(a) {
	exact Pick(a, ...) // ERROR "cannot infer the argument b of Pick"
}

func InTerm(a, b Pt, h a != b) Nat {
	c, ... := Mk(a, b, ...) // ERROR "allowed in tactic blocks only"
	0
}

theorem TooMany(a, b Pt, h a != b) False {
	c, hq, x, ... := Mk(a, b, ...) // ERROR "too many names"
}

func Conv(a Pt) Nat { Nat(...) } // ERROR "remaining arguments"
