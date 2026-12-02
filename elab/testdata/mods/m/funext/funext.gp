package funext

import _ "std/logic"

// funext (§7.4).

theorem Ext(f, g func(Nat) Nat, h forall(x Nat) f(x) == g(x)) f == g {
	funext x
	exact h(x)
}

// Without names, the parameter's name.
theorem ExtDefault(f, g func(n Nat) Nat, h forall(x Nat) f(x) == g(x)) f == g {
	funext
	exact h(n)
}

// Several arguments.
theorem Ext2(f, g func(Nat, Nat) Nat, h forall(x, y Nat) f(x, y) == g(x, y)) f == g {
	funext x, y
	exact h(x, y)
}

// Dependent functions, and lambdas.
theorem ExtLam(f func(Nat) Nat) (func(n Nat) { f(n) + 0 }) == f {
	funext n
	rfl
}

theorem ExtDep[B func(Nat) Type](f, g func(x Nat) B(x), h forall(x Nat) f(x) == g(x)) f == g {
	funext x
	exact h(x)
}
