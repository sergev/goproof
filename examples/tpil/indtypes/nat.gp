// Theorem Proving in Lean 4, "Inductive Types": inductively defined
// types. MyNat and MyList stand for the book's Hidden.Nat and Hidden.List.
package indtypes

type MyNat inductive {
	Zero
	Succ(n MyNat)
}

func (m MyNat) Add(n MyNat) MyNat {
	switch n {
	case Zero:    m
	case Succ(k): Succ(m.Add(k))
	}
}

// The instance makes + work on MyNat.
instance MyNatAdd Add[MyNat] {add: MyNat.Add}

#eval MyNat.Succ(Succ(Zero)).Add(Succ(Zero)) // MyNat.Succ(MyNat.Succ(MyNat.Succ(MyNat.Zero)))

theorem AddZero(m MyNat) m + MyNat.Zero == m { rfl }
theorem AddSucc(m, n MyNat) m + MyNat.Succ(n) == MyNat.Succ(m+n) { rfl }

// By the recursor, with the motive given, as in the book.
theorem ZeroAddRec(n MyNat) MyNat.Zero + n == n {
	exact MyNat.Rec[motive: func(x MyNat) { MyNat.Zero + x == x }](
		Eq.Refl,
		func(n MyNat, ih MyNat.Zero + n == n) {
			proof {
				calc {
					MyNat.Zero + MyNat.Succ(n) == MyNat.Succ(MyNat.Zero+n) : Eq.Refl
					_ == MyNat.Succ(n)                                     : proof { rewrite ih }
				}
			}
		},
		n,
	)
}

theorem AddAssocRec(m, n, k MyNat) m + n + k == m + (n+k) {
	exact MyNat.Rec[motive: func(k MyNat) { m + n + k == m + (n+k) }](
		Eq.Refl,
		func(k MyNat, ih m + n + k == m + (n+k)) { CongrArg(MyNat.Succ, ih) },
		k,
	)
}

// By induction, the usual way.

theorem ZeroAdd(n MyNat) MyNat.Zero + n == n {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): rewrite AddSucc, ih
	}
}

theorem SuccAdd(m, n MyNat) MyNat.Succ(m) + n == MyNat.Succ(m+n) {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): rewrite AddSucc, ih
	}
}

theorem AddComm(m, n MyNat) m + n == n + m {
	induction n {
	case Zero:        rewrite ZeroAdd
	case Succ(k, ih): rewrite AddSucc, SuccAdd, ih
	}
}

theorem AddAssoc(m, n, k MyNat) m + n + k == m + (n+k) {
	induction k {
	case Zero:        rfl
	case Succ(j, ih): rewrite AddSucc(m+n, j), AddSucc(n, j), AddSucc(m, n+j), ih
	}
}

// Lists.

type MyList[A Type] inductive {
	Nil
	Cons(h A, t MyList[A])
}

var [A Type]

func (as MyList[A]) Append(bs MyList[A]) MyList[A] {
	switch as {
	case Nil:        bs
	case Cons(a, t): Cons(a, t.Append(bs))
	}
}

theorem NilAppend(as MyList[A]) MyList.Nil.Append(as) == as { rfl }

theorem ConsAppend(a A, as, bs MyList[A]) MyList.Cons(a, as).Append(bs) == MyList.Cons(a, as.Append(bs)) {
	rfl
}

theorem (as MyList[A]) AppendNil() as.Append(MyList.Nil) == as {
	induction as {
	case Nil:            rfl
	case Cons(a, t, ih): rewrite ConsAppend, ih
	}
}

theorem (as MyList[A]) AppendAssoc(bs, cs MyList[A]) as.Append(bs).Append(cs) == as.Append(bs.Append(cs)) {
	induction as {
	case Nil:            rfl
	case Cons(a, t, ih): unfold MyList.Append; rewrite ih
	}
}

// Trees, finitely and infinitely branching.

type BinaryTree inductive {
	Leaf
	Node(l, r BinaryTree)
}

type CBTree inductive {
	Leaf
	Sup(f func(Nat) CBTree)
}

func (t CBTree) Succ() CBTree { CBTree.Sup(func(_ Nat) { t }) }

func ToCBTree(n Nat) CBTree {
	switch n {
	case 0:     CBTree.Leaf
	case k + 1: ToCBTree(k).Succ()
	}
}

func Omega() CBTree { CBTree.Sup(ToCBTree) }
