// errorcheck

package p

theorem notEqual(a, b Int) (a + b)^2 == a^2 + b^2 {
	ring // ERROR "ring could not prove the equation: its sides are\n  a\^2 \+ 2\*a\*b \+ b\^2\nand\n  a\^2 \+ b\^2"
}

theorem notEquation(a Int) a < a + 1 {
	ring // ERROR "ring: the target a < a \+ 1 is not an equation"
}

theorem notRing(p, q Prop) (p && q) == (q && p) {
	ring // ERROR "ring: Prop is not a commutative semiring"
}
