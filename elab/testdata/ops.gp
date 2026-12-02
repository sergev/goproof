package p

// Operators, literals, selectors, and composite literals (§5.7–§5.9).

func two() Nat { 1 + 1 }

theorem TwoPlusTwo() 2 + 2 == 4 { exact Eq.Refl[Nat, 4] }

theorem Arith() 2*3 + 10/3 - 1 == 8 { exact Eq.Refl[Nat, 8] }

theorem Pow() 2^10 % 1000 == 24 { exact Eq.Refl[Nat, 24] }

theorem Lt() 2 < 3 { exact Eq.Refl[Bool, true] }

theorem Le() 3 <= 3 && 5 > 2 && 5 >= 5 { exact {Eq.Refl[Bool, true], Eq.Refl[Bool, true], Eq.Refl[Bool, true]} }

theorem Ne() 1 != 2 -> True { exact func(h 1 != 2) { True.Intro } }

theorem AndIntro(a, b Prop, ha a, hb b) a && b { exact And{ha, hb} }

theorem AndKeyed(a, b Prop, ha a, hb b) a && b { exact And{right: hb, left: ha} }

theorem AndElim(a, b Prop, h a && b) a { exact h.left }

theorem OrIntro(a, b Prop, h a) a || b { exact Inl(h) }

theorem IffRefl(a Prop) a <-> a { exact {func(h a) { h }, func(h a) { h }} }

theorem NotFalse() !False { exact func(h False) { h } }

theorem ExistsTwo() exists(n Nat) n + n == 4 { exact {2, Eq.Refl[Nat, 4]} }

theorem ExistsPair() exists(m, n Nat) m < n { exact {0, 1, Eq.Refl[Bool, true]} }

theorem Nested(a, b, c Prop, ha a, hb b, hc c) a && b && c { exact {ha, hb, hc} }

// A Bool operand of a logical operator is b == true.
func both(b Bool) Prop { b && true }

theorem BothTrue() both(true) { exact {Eq.Refl[Bool, true], Eq.Refl[Bool, true]} }

type Point struct {
	x, y Nat
}

func origin() Point { {0, 0} }

func px(p Point) Nat { p.x }

theorem PX() (Point{x: 1, y: 2}).x == 1 { exact Eq.Refl[Nat, 1] }

func letter() Char { 'a' }

func greeting() String { "hi" }

theorem Str() "ab" == String.Mk(List.Cons[Char]('a', List.Cons[Char]('b', List.Nil[Char]))) {
	exact Eq.Refl[String, "ab"]
}

theorem CharVal() 'a'.val == 97 { exact Eq.Refl[Nat, 97] }

// Unqualified constructors take their type from the expected type.
func empty() List[Nat] { Nil }

func single(n Nat) List[Nat] { Cons(n, Nil) }

theorem NilLeft() Nil == List.Nil[Nat] { exact Eq.Refl[List[Nat], Nil] }

theorem NilRight() List.Nil[Nat] == Nil { exact Eq.Refl[List[Nat], Nil] }

// Bitwise operators through their classes (§5.7).
func bits(a, b Bool) Bool { a&b | ~a ~ b }

#eval bits(true, false)
#eval bits(false, false)
#print bits
