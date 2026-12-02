package order

// Nat.
theorem natLtIffLeNotLe(a, b Nat) a < b <-> a <= b && !(b <= a) {
	constructor
	intro h; constructor; omega; omega
	intro {h1, h2}; omega
}

instance NatPreorder Preorder[Nat] {LE: NatLE, LT: NatLT, LeRefl: Nat.LeRefl, LeTrans: Nat.LeTrans, LtIffLeNotLe: natLtIffLeNotLe}

instance NatPartialOrder PartialOrder[Nat] {Preorder: NatPreorder, LeAntisymm: Nat.LeAntisymm}

instance NatLinearOrder LinearOrder[Nat] {
	PartialOrder: NatPartialOrder,
	LeTotal:      Nat.LeTotal,
	DecLe:        func(a, b Nat) Decidable[a <= b] { BoolDec },
}

theorem NatMin(a, b Nat) Min(a, b) == a.Min(b) { rfl }

theorem NatMax(a, b Nat) Max(a, b) == a.Max(b) { rfl }

// Int.
theorem intLtIffLeNotLe(a, b Int) a < b <-> a <= b && !(b <= a) {
	constructor
	intro h; constructor; omega; omega
	intro {h1, h2}; omega
}

theorem intLeAntisymm(a, b Int, h1 a <= b, h2 b <= a) a == b { omega }

theorem intLeTotal(a, b Int) a <= b || b <= a {
	cases IntDecLe[a, b] {
	case IsTrue(h):  left; exact h
	case IsFalse(h): right; omega
	}
}

instance IntPreorder Preorder[Int] {LE: IntLE, LT: IntLT, LeRefl: Int.LeRefl, LeTrans: Int.LeTrans, LtIffLeNotLe: intLtIffLeNotLe}

instance IntPartialOrder PartialOrder[Int] {Preorder: IntPreorder, LeAntisymm: intLeAntisymm}

instance IntLinearOrder LinearOrder[Int] {PartialOrder: IntPartialOrder, LeTotal: intLeTotal, DecLe: func(a, b Int) Decidable[a <= b] { IntDecLe }}

// Bool: false < true.
instance BoolLE LE[Bool] {le: func(a, b Bool) { or(not(a), b) == true }}

instance BoolLT LT[Bool] {lt: func(a, b Bool) { and(not(a), b) == true }}

theorem boolLeRefl(a Bool) a <= a {
	cases a {
	case false: rfl
	case true:  rfl
	}
}

theorem boolLeTrans(a, b, c Bool, h1 a <= b, h2 b <= c) a <= c {
	cases a {
	case false: rfl
	case true:
		cases b {
		case false: injection h1
		case true:  exact h2
		}
	}
}

theorem boolLtIffLeNotLe(a, b Bool) a < b <-> a <= b && !(b <= a) {
	cases a {
	case false:
		cases b {
		case false: constructor; intro h; injection h; intro {_, h}; exfalso; exact h(Eq.Refl)
		case true:  constructor; intro _; constructor; rfl; intro h; injection h; intro _; rfl
		}
	case true:
		cases b {
		case false: constructor; intro h; injection h; intro {h, _}; exact h
		case true:  constructor; intro h; injection h; intro {_, h}; exfalso; exact h(Eq.Refl)
		}
	}
}

theorem boolLeAntisymm(a, b Bool, h1 a <= b, h2 b <= a) a == b {
	cases a {
	case false:
		cases b {
		case false: rfl
		case true:  exact h2
		}
	case true:
		cases b {
		case false: exact h1.Symm()
		case true:  rfl
		}
	}
}

theorem boolLeTotal(a, b Bool) a <= b || b <= a {
	cases a {
	case false: left; rfl
	case true:
		right
		cases b {
		case false: rfl
		case true:  rfl
		}
	}
}

instance BoolPreorder Preorder[Bool] {LE: BoolLE, LT: BoolLT, LeRefl: boolLeRefl, LeTrans: boolLeTrans, LtIffLeNotLe: boolLtIffLeNotLe}

instance BoolPartialOrder PartialOrder[Bool] {Preorder: BoolPreorder, LeAntisymm: boolLeAntisymm}

instance BoolLinearOrder LinearOrder[Bool] {PartialOrder: BoolPartialOrder, LeTotal: boolLeTotal, DecLe: func(a, b Bool) Decidable[a <= b] { BoolDec }}

theorem BoolMin(a, b Bool) Min(a, b) == and(a, b) {
	cases a {
	case false:
		cases b {
		case false: rfl
		case true:  rfl
		}
	case true:
		cases b {
		case false: rfl
		case true:  rfl
		}
	}
}

theorem BoolMax(a, b Bool) Max(a, b) == or(a, b) {
	cases a {
	case false:
		cases b {
		case false: rfl
		case true:  rfl
		}
	case true:
		cases b {
		case false: rfl
		case true:  rfl
		}
	}
}
