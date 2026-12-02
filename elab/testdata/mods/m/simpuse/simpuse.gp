package simpuse

import "example.com/m/simpmid"

@simp
theorem local(n Nat) n + 0 == n { rfl }

theorem useMid(n Nat) n + n == n + n { exact simpmid.Twice(n) }
