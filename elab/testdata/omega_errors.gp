// errorcheck

package p

theorem notTrue(a Nat) a < a {
	omega // ERROR "omega could not prove the goal from the facts"
}

theorem nonlinear(x, y Int, h x * y == 1) x == 1 || x == -1 {
	omega // ERROR "omega could not prove the goal"
}

theorem notArith(p Prop) p {
	omega // ERROR "omega: the target p is not a decidable proposition"
}
