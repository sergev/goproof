package p

func xs() List[Nat] { List[Nat]{1,2,  3} }
func ys() List[List[Nat]] { {{1},{ },{2,3,}} }
func zs() List[Nat] {
	List[Nat]{
		1,
		2,
	}
}
func f(xs List[Nat]) Nat {
	switch xs {
	case {}: 0
	case {x}: x
	case {x,y}|{x,y,_}: x+y
	default: 0
	}
}

theorem LitStart(x Nat) List[Nat]{x,  x} != {} { simp }

func litIf(xs List[Nat]) Nat { if xs == {} { 0 } else { 1 } }

func litSwitch(n Nat) Nat {
	switch List[Nat]{n},  n {
	case {x}, _: x
	default: 0
	}
}
