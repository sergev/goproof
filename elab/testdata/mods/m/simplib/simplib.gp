package simplib

func Double(n Nat) Nat { n + n }

@simp
theorem DoubleZero() Double(0) == 0 { rfl }
