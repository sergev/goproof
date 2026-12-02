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
