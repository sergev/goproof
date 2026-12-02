package meth

import "example.com/m/lib"

// Methods that lib declares on Nat, and their equations.
theorem T(n Nat) n.Triple() == n + n + n { rfl }

theorem F() Nat.Fact(3) == 6 { exact Eq.Refl }

theorem FactSucc(k Nat) (k + 1).Fact() == k.Fact() * (k+1) { exact Nat.Fact.Eq2 }

theorem Unfolded(k Nat) (k + 1).Fact() == k.Fact() * (k+1) {
	unfold Nat.Fact
	rfl
}

// A nested type of lib, with its auxiliary type.
func leaf(n Nat) lib.Tree { lib.Tree.Node(n, Nil) }

#check lib.Tree.Node
#check lib.Tree.List.ToList
#eval lib.Tree.List.ToList(Cons(leaf(1), Nil))
#check lib.Nat.Fact.Unfold
