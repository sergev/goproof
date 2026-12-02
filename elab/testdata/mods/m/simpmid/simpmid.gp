package simpmid

import "example.com/m/simplib"

@simp
theorem Twice(n Nat) simplib.Double(n) == n + n { rfl }
