package p

// The laws of division and of the casts to Int, in the prelude (§6.13).

theorem divMod(n Nat) 3*(n/3) + n%3 == n { exact n.DivAddMod(3) }

theorem modLt(n Nat) n % 3 < 3 { exact n.ModLt(3, Nat.ZeroLe(2)) }

theorem castLe(a, b Nat, h a <= b) Int.OfNat(a) <= Int.OfNat(b) { exact a.OfNatLe(b, h) }

theorem castSub(m, n Nat, h n <= m) Int.OfNat(m - n) == Int.OfNat(m) - Int.OfNat(n) { exact m.OfNatSub(n, h) }

theorem castAdd(a, b Nat) Int.OfNat(a + b) == Int.OfNat(a) + Int.OfNat(b) { rfl }

theorem castMul(a, b Nat) Int.OfNat(a * b) == Int.OfNat(a) * Int.OfNat(b) { rfl }

theorem truncated(m, n Nat, h m <= n) m - n == 0 { exact m.SubEqZero(n, h) }
