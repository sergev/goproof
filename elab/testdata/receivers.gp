package p

// Receivers written with the operators that denote prelude types (§6.5).
var (
	[u Level]
	[A Sort(u)]
	[a, b A]
	[P, Q Prop]
)

theorem (h a == b) Flip() b == a { exact h.Symm() }

theorem (h P && Q) Swap() Q && P { exact And.Mk(h.right, h.left) }

theorem (h P || Q) Swap() Q || P {
	exact switch h {
	case Inl(p): Or.Inr(p)
	case Inr(q): Or.Inl(q)
	}
}

theorem (h P <-> Q) Flip() Q <-> P { exact Iff.Mk(h.mpr, h.mp) }

theorem Uses(h 1 == 1, g P && Q) Q && P {
	exact g.Swap()
}

#check Eq.Flip
#check Or.Swap
