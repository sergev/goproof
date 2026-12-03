package p

// The tactics of M14, and locations.
theorem T(x Nat) P {
	clear   h1,h2
	rename x   as y
	specialize   h( 3 ,y )
	generalize f(y)+1==z   as  hz
	subst  hz
	injection h   as h1 ,h2
	funext   a,b
	funext
	trace
	simp at   *
	rewrite h at h2 ,|-
	unfold f at|-
	induction n   using StrongRec[motive:P]  generalizing m {
	case step(n, ih): omega
	}
}

// The if tactic.
theorem I(x Nat) P {
	if   h:=x<=3 {omega}   else   if x==4 { rfl } else {
		simp   h
	}
}

// The automation of M17.
theorem A(x Nat) P {
	simp?   only f,*  at h
	simp *
	ring
	linarith   h1,h2
	auto( depth:8 , )   f
}

theorem Rest(a, b Pt, h a != b) Q(a) {
	c,   ...   := Mk(a,  b,  ...)
	exact Use(c,...)
}
