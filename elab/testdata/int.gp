package p

// Integers (§6.13), with the functions that stand in for their operators.

#eval Int.OfNat(3).Sub(Int.OfNat(5))
#eval Int.NegSucc(2).Mul(Int.NegSucc(3))
#eval Int.OfNat(4).Mul(Int.NegSucc(1))
#eval Int.NegSucc(4).Add(Int.OfNat(9)).Neg()

// Operators and numerals through the classes of the prelude (§5.7, §5.8).
func f(a, b Int) Int { a * b - 3 + -a }

func two() Int { 2 }

#eval f(4, -2)
#eval two()*two() - 7
#check f
#print f
#reduce two() < 5

theorem numeral() two() + 3 == 5 { rfl }

theorem flip(a, b Int, h a < b) b > a { exact h }

#check numeral
#check flip

// Coercions at conversions (§5.6).
func toInt(n Nat) Int { Int(n) }

#eval toInt(5) - 7
#print toInt

theorem coeAdd(m, n Nat) Int(m + n) == Int(m) + Int(n) { rfl }
