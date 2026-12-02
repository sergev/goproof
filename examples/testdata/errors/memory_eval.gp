// errorcheck -maxmem=128MiB

package p

// §6.1: an #eval that exceeds the memory limit.

type Tree inductive {
	Leaf
	Node(l Tree, r Tree)
}

// full(n) has 2^n leaves, shared; #eval writes them out.
func full(n Nat) Tree {
	switch n {
	case Zero:    Leaf
	case Succ(k): Node(full(k), full(k))
	}
}

#eval full(40) // ERROR "memory limit exceeded \(128MiB\)"
