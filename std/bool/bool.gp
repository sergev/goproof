// Package bool proves facts about Booleans: the laws of not, and, or, and
// decide. The prelude has the units and zeros of and and or, and NotNot.
package bool

var [p Prop]

// Not.
@simp
theorem NotTrue() not(true) == false { rfl }

@simp
theorem NotFalse() not(false) == true { rfl }

@simp
theorem (x Bool) NotEqTrue() not(x) == true <-> x == false {
	cases x {
	case false: simp
	case true:  simp
	}
}

@simp
theorem (x Bool) NotEqFalse() not(x) == false <-> x == true {
	cases x {
	case false: simp
	case true:  simp
	}
}

@simp
theorem (x Bool) NeTrue() x != true <-> x == false {
	cases x {
	case false: simp
	case true:  simp
	}
}

@simp
theorem (x Bool) NeFalse() x != false <-> x == true {
	cases x {
	case false: simp
	case true:  simp
	}
}

// And and or.
theorem (x Bool) AndComm(y Bool) and(x, y) == and(y, x) {
	cases x {
	case false:
		cases y {
		case false: rfl
		case true:  rfl
		}
	case true:
		cases y {
		case false: rfl
		case true:  rfl
		}
	}
}

theorem (x Bool) AndAssoc(y, z Bool) and(and(x, y), z) == and(x, and(y, z)) {
	cases x {
	case false: rfl
	case true:  rfl
	}
}

theorem (x Bool) OrComm(y Bool) or(x, y) == or(y, x) {
	cases x {
	case false:
		cases y {
		case false: rfl
		case true:  rfl
		}
	case true:
		cases y {
		case false: rfl
		case true:  rfl
		}
	}
}

theorem (x Bool) OrAssoc(y, z Bool) or(or(x, y), z) == or(x, or(y, z)) {
	cases x {
	case false: rfl
	case true:  rfl
	}
}

@simp
theorem (x Bool) AndSelf() and(x, x) == x {
	cases x {
	case false: rfl
	case true:  rfl
	}
}

@simp
theorem (x Bool) OrSelf() or(x, x) == x {
	cases x {
	case false: rfl
	case true:  rfl
	}
}

@simp
theorem (x Bool) AndNotSelf() and(x, not(x)) == false {
	cases x {
	case false: rfl
	case true:  rfl
	}
}

@simp
theorem (x Bool) OrNotSelf() or(x, not(x)) == true {
	cases x {
	case false: rfl
	case true:  rfl
	}
}

theorem (x Bool) AndOrDistrib(y, z Bool) and(x, or(y, z)) == or(and(x, y), and(x, z)) {
	cases x {
	case false: rfl
	case true:  rfl
	}
}

theorem (x Bool) OrAndDistrib(y, z Bool) or(x, and(y, z)) == and(or(x, y), or(x, z)) {
	cases x {
	case false: rfl
	case true:  rfl
	}
}

// De Morgan's laws.
@simp
theorem (x Bool) NotAnd(y Bool) not(and(x, y)) == or(not(x), not(y)) {
	cases x {
	case false: rfl
	case true:  rfl
	}
}

@simp
theorem (x Bool) NotOr(y Bool) not(or(x, y)) == and(not(x), not(y)) {
	cases x {
	case false: rfl
	case true:  rfl
	}
}

// And and or as propositions.
@simp
theorem (x Bool) AndEqTrueIff(y Bool) and(x, y) == true <-> x == true && y == true {
	cases x {
	case false: simp
	case true:  simp
	}
}

@simp
theorem (x Bool) OrEqTrueIff(y Bool) or(x, y) == true <-> x == true || y == true {
	cases x {
	case false: simp
	case true:  simp
	}
}

@simp
theorem (x Bool) AndEqFalseIff(y Bool) and(x, y) == false <-> x == false || y == false {
	cases x {
	case false: simp
	case true:  simp
	}
}

@simp
theorem (x Bool) OrEqFalseIff(y Bool) or(x, y) == false <-> x == false && y == false {
	cases x {
	case false: simp
	case true:  simp
	}
}

// Decide.
@simp
theorem DecideEqTrueIff[d Decidable[p]]() decide(p) == true <-> p {
	constructor
	intro h; exact OfDecideEqTrue(d)(h)
	intro h
	cases d {
	case IsFalse(n): exfalso; exact n(h)
	case IsTrue(_):  rfl
	}
}

@simp
theorem DecideEqFalseIff[d Decidable[p]]() decide(p) == false <-> !p {
	constructor
	intro h; exact OfDecideEqFalse(d)(h)
	intro h
	cases d {
	case IsFalse(_): rfl
	case IsTrue(t):  exfalso; exact h(t)
	}
}

@simp
theorem DecideTrue() decide(True) == true { rfl }

@simp
theorem DecideFalse() decide(False) == false { rfl }

// A Boolean is its own decision.
@simp
theorem (x Bool) DecideEq() decide(x == true) == x {
	cases x {
	case false: rfl
	case true:  rfl
	}
}

// Cases on a Boolean.
theorem (x Bool) EqFalseOrEqTrue() x == false || x == true {
	cases x {
	case false: left; rfl
	case true:  right; rfl
	}
}
