package prelude

// Facts about Nat for the proofs about Int.

// (a + b) + (c + d) == (a + c) + (b + d).
theorem (a Nat) addAddAdd(b, c, d Nat) a + b + (c+d) == a + c + (b+d) {
	rewrite a.AddAssoc(b, c+d), b.AddLeftComm(c, d), <-a.AddAssoc(c, b+d)
}

theorem (n Nat) addSubAdd(m, k Nat) (n + k) - (m+k) == n - m {
	induction k {
	case Zero: rfl
	case Succ(j, ih):
		show (n + j + 1) - (m+j+1) == n - m
		rewrite (n + j).SuccSubSucc(m + j), ih
	}
}
