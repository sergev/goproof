package p

// Nested inductive types (§6.7.2): each nested occurrence becomes an
// auxiliary type of a mutual group.

// Rose trees.
type Tree[A Type] inductive {
	Node(label A, children List[Tree[A]])
}

#check Tree.Node
#check Tree.List
#check Tree.List.Cons
#print Tree
#print Tree.List

// Constructors resolve through the auxiliary type.
func leaf(n Nat) Tree[Nat] { Node(n, Nil) }

func two() Tree[Nat] { Node(1, Cons(leaf(2), Cons(leaf(3), Nil))) }

#check two()

// Children in pairs.
type PTree inductive {
	Leaf
	Branch(kids Prod[PTree, PTree])
}

#check PTree.Branch
#check PTree.Prod.Mk

// Occurrences that nest.
type LTree inductive {
	Node(rows List[List[LTree]])
}

#check LTree.Node
#check LTree.List
#check LTree.List2
#check LTree.List.Cons
#check LTree.List2.Cons

// The derived constants.
#check Tree.List.CasesOn
#check Tree.BRecOn
