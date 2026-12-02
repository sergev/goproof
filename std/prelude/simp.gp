package prelude

// The basic laws of the default simp set (spec §7.8).

var (
	[u Level]
	[A Sort(u)]
	[a Prop]
)

// The connectives with True and False.
@simp
theorem AndTrue() a && True <-> a {
	exact Iff.Mk(func(h a && True) { h.left }, func(h a) { And.Mk(h, True.Intro) })
}

@simp
theorem TrueAnd() True && a <-> a {
	exact Iff.Mk(func(h True && a) { h.right }, func(h a) { And.Mk(True.Intro, h) })
}

@simp
theorem AndFalse() a && False <-> False {
	exact Iff.Mk(func(h a && False) { h.right }, func(h False) { False.Rec[motive: func(_ False) { a && False }](h) })
}

@simp
theorem FalseAnd() False && a <-> False {
	exact Iff.Mk(func(h False && a) { h.left }, func(h False) { False.Rec[motive: func(_ False) { False && a }](h) })
}

@simp
theorem OrTrue() a || True <-> True {
	exact Iff.Mk(func(_ a || True) { True.Intro }, func(h True) { Or.Inr(h) })
}

@simp
theorem TrueOr() True || a <-> True {
	exact Iff.Mk(func(_ True || a) { True.Intro }, func(h True) { Or.Inl(h) })
}

@simp
theorem OrFalse() a || False <-> a {
	exact Iff.Mk(func(h a || False) { Or.Rec[motive: func(_ a || False) { a }](func(x a) { x }, func(f False) { False.Rec[motive: func(_ False) { a }](f) }, h) }, func(h a) { Or.Inl(h) })
}

@simp
theorem FalseOr() False || a <-> a {
	exact Iff.Mk(func(h False || a) { Or.Rec[motive: func(_ False || a) { a }](func(f False) { False.Rec[motive: func(_ False) { a }](f) }, func(x a) { x }, h) }, func(h a) { Or.Inr(h) })
}

@simp
theorem NotTrue() !True <-> False {
	exact Iff.Mk(func(h !True) { h(True.Intro) }, func(h False) { False.Rec[motive: func(_ False) { !True }](h) })
}

@simp
theorem NotFalseIff() !False <-> True {
	exact Iff.Mk(func(_ !False) { True.Intro }, func(_ True) { func(h False) { h } })
}

@simp
theorem TrueImp() (True -> a) <-> a {
	exact Iff.Mk(func(h True -> a) { h(True.Intro) }, func(h a) { func(_ True) { h } })
}

@simp
theorem FalseImp() (False -> a) <-> True {
	exact Iff.Mk(func(_ False -> a) { True.Intro }, func(_ True) { func(f False) { False.Rec[motive: func(_ False) { a }](f) } })
}

@simp
theorem EqSelf(x A) (x == x) <-> True {
	exact Iff.Mk(func(_ x == x) { True.Intro }, func(_ True) { Eq.Refl })
}

@simp
theorem IffSelf() (a <-> a) <-> True {
	exact Iff.Mk(func(_ a <-> a) { True.Intro }, func(_ True) { Iff.Mk(func(x a) { x }, func(x a) { x }) })
}

// The Boolean functions.
@simp
theorem (b Bool) AndTrue() and(b, true) == b {
	exact switch b {
	case false: Eq.Refl
	case true:  Eq.Refl
	}
}

@simp
theorem (b Bool) TrueAnd() and(true, b) == b { exact Eq.Refl }

@simp
theorem (b Bool) AndFalse() and(b, false) == false {
	exact switch b {
	case false: Eq.Refl
	case true:  Eq.Refl
	}
}

@simp
theorem (b Bool) FalseAnd() and(false, b) == false { exact Eq.Refl }

@simp
theorem (b Bool) OrTrue() or(b, true) == true {
	exact switch b {
	case false: Eq.Refl
	case true:  Eq.Refl
	}
}

@simp
theorem (b Bool) TrueOr() or(true, b) == true { exact Eq.Refl }

@simp
theorem (b Bool) OrFalse() or(b, false) == b {
	exact switch b {
	case false: Eq.Refl
	case true:  Eq.Refl
	}
}

@simp
theorem (b Bool) FalseOr() or(false, b) == b { exact Eq.Refl }

@simp
theorem (b Bool) NotNot() not(not(b)) == b {
	exact switch b {
	case false: Eq.Refl
	case true:  Eq.Refl
	}
}
