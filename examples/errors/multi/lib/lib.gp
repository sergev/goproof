package lib

func Double(n Nat) Nat { helper(n) + n }

func helper(n Nat) Nat { n }

func (n Nat) Twice() Nat { n + n }
