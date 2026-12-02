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

// Conversions to and from the occurrences, and their inverse theorems.
#check Tree.List.ToList
#check Tree.List.OfList
#check Tree.List.ToListOfList
#check Tree.List.OfListToList
#axioms Tree.List.ToListOfList
#axioms Tree.List.OfListToList
#check PTree.Prod.ToProd
#check PTree.Prod.ToProdOfProd
#check LTree.List.ToList
#check LTree.List.ToListOfList
#check LTree.List.OfListToList

#eval Tree.List.ToList(Cons(leaf(2), Cons(leaf(3), Nil)))
#eval Tree.List.ToList(Tree.List.OfList(List.Cons(leaf(4), List.Nil)))
#eval LTree.List.ToList(LTree.List.OfList(List.Cons(List.Cons(LTree.Node(LTree.List.Nil), List.Nil), List.Nil)))

// Recursion over a tree and its children is mutual structural recursion.
// An auxiliary type may be a receiver (§6.7.2).
var [A Type]

func (t Tree[A]) size() Nat {
	switch t {
	case Node(_, cs): cs.size() + 1
	}
}

func (cs Tree.List[A]) size() Nat {
	switch cs {
	case Nil:        0
	case Cons(t, r): t.size() + r.size()
	}
}

func (xs List[A]) app(ys List[A]) List[A] {
	switch xs {
	case Nil:        ys
	case Cons(x, r): Cons(x, r.app(ys))
	}
}

func (t Tree[A]) flatten() List[A] {
	switch t {
	case Node(a, cs): Cons(a, flattenAll(cs))
	}
}

func flattenAll(cs Tree.List[A]) List[A] {
	switch cs {
	case Nil:        Nil
	case Cons(t, r): t.flatten().app(flattenAll(r))
	}
}

func (t Tree[A]) mirror() Tree[A] {
	switch t {
	case Node(a, cs): Node(a, mirrorAll(cs, Nil))
	}
}

func mirrorAll(cs, acc Tree.List[A]) Tree.List[A] {
	switch cs {
	case Nil:        acc
	case Cons(t, r): mirrorAll(r, Cons(t.mirror(), acc))
	}
}

// A List function applies to the children through ToList.
func (xs List[A]) length() Nat {
	switch xs {
	case Nil:        0
	case Cons(_, r): r.length() + 1
	}
}

func (t Tree[A]) degree() Nat {
	switch t {
	case Node(_, cs): Tree.List.ToList(cs).length()
	}
}

func three() Tree[Nat] { Node(1, Cons(two(), Cons(leaf(4), Nil))) }

#eval three().size()
#eval three().flatten()
#eval three().mirror().flatten()
#eval three().degree()

#check Tree.size.Eq1
#check Tree.List.size.Eq2
#check flattenAll.Eq2
#check Tree.mirror.Eq1
#check mirrorAll.Eq2
#check mirrorAll.Unfold

theorem sizePos(t Tree[A]) 0 < t.size() {
	cases t {
	case Node(_, cs): rfl
	}
}

theorem MirrorNode(a A, cs Tree.List[A]) Tree.Node(a, cs).mirror() == Tree.Node(a, mirrorAll(cs, Nil)) { exact Tree.mirror.Eq1 }

// Patterns go through the auxiliary type.
func firstChild(t, d Tree[A]) Tree[A] {
	switch t {
	case Node(_, Cons(c, _)): c
	default:                  d
	}
}

#eval firstChild(three(), leaf(0)).flatten()
#eval firstChild(leaf(5), leaf(0)).flatten()

// The output of #eval, pasted back.
#eval Tree.Node(1, {Tree.Node(2, {})})
theorem PasteNested() Tree.List.ToList(Cons(leaf(2), Nil)) == (List[Tree[Nat]]{Tree.Node(2, {})}) { rfl }

// List patterns and literals on nested occurrences.
func isLeaf(t Tree[A]) Bool {
	switch t {
	case Node(_, {}): true
	default:          false
	}
}

func onlyChild(t Tree[A], d A) A {
	switch t {
	case Node(_, {Node(x, _)}): x
	default:                    d
	}
}

#eval List{isLeaf(leaf(1)), isLeaf(Tree.Node(1, {leaf(2)}))}
#eval onlyChild(Tree.Node(1, {leaf(7)}), 0)
#eval LTree.Node({{LTree.Node({})}, {}})
