package examples

type List[A Type] inductive {
    Nil
    Cons(head A, tail List[A])
}

// Methods. In each receiver, A is bound as an implicit parameter, as in Go.

func (xs List[A]) length() Nat {
    switch xs {
    case Nil:        Zero
    case Cons(_, t): Succ(t.length())
    }
}

func (xs List[A]) append(ys List[A]) List[A] {
    switch xs {
    case Nil:        ys
    case Cons(h, t): Cons(h, t.append(ys))
    }
}

func (xs List[A]) reverse() List[A] {
    switch xs {
    case Nil:        Nil
    case Cons(h, t): t.reverse().append(Cons(h, Nil))
    }
}

// A theorem with a receiver: xs.AppendNil() proves xs.append(Nil) == xs.
theorem (xs List[A]) AppendNil() xs.append(Nil) == xs {
    induction xs {
    case Nil:           rfl
    case Cons(h, t, ih): show List.Cons(h, t.append(Nil)) == List.Cons(h, t)
                         rewrite ih
    }
}

theorem AppendAssoc[A Type](xs, ys, zs List[A]) xs.append(ys).append(zs) == xs.append(ys.append(zs)) {
    induction xs {
    case Nil:            rfl
    case Cons(h, t, ih): show List.Cons(h, t.append(ys).append(zs)) == List.Cons(h, t.append(ys.append(zs)))
                         rewrite ih
    }
}

// The length of an append, first with the sum in the order that follows
// the recursion of add (nat.gp), then in the natural order.
theorem LengthAppendRev[A Type](xs, ys List[A]) xs.append(ys).length() == add(ys.length(), xs.length()) {
    induction xs {
    case Nil:            rfl
    case Cons(_, t, ih): show Nat.Succ(t.append(ys).length()) == Nat.Succ(add(ys.length(), t.length()))
                         rewrite ih
    }
}

theorem LengthAppend[A Type](xs, ys List[A]) xs.append(ys).length() == add(xs.length(), ys.length()) {
    rewrite LengthAppendRev(xs, ys), AddComm(ys.length(), xs.length())
}

theorem ReverseAppend[A Type](xs, ys List[A]) xs.append(ys).reverse() == ys.reverse().append(xs.reverse()) {
    induction xs {
    case Nil:
        show ys.reverse() == ys.reverse().append(Nil)
        rewrite ys.reverse().AppendNil()
    case Cons(h, t, ih):
        show t.append(ys).reverse().append(Cons(h, Nil)) ==
            ys.reverse().append(t.reverse().append(Cons(h, Nil)))
        rewrite ih, AppendAssoc(ys.reverse(), t.reverse(), Cons(h, Nil))
    }
}

theorem ReverseReverse[A Type](xs List[A]) xs.reverse().reverse() == xs {
    induction xs {
    case Nil:
        rfl
    case Cons(h, t, ih):
        show t.reverse().append(Cons(h, Nil)).reverse() == Cons(h, t)
        rewrite ReverseAppend(t.reverse(), Cons(h, Nil)), ih
    }
}

// Without an expected type, constructors must be qualified.
#eval List.Cons(1, List.Cons(2, List.Nil)).reverse()    // Cons(2, Cons(1, Nil))
#check List.Nil[Nat]                                     // List[Nat]
