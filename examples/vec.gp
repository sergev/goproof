package examples

// Vectors: lists whose length is part of the type. The parameter A is the
// same for all constructors; the index n varies.
type Vec[A Type] inductive(n Nat) {
    Nil                      : Vec[A](0)
    Cons(x A, xs Vec[A](n))  : Vec[A](n + 1)
}

var (
    [A Type]
    [n, m Nat]
)

// head is total: a vector of length n + 1 cannot be Nil, so one case
// covers every value.
func (v Vec[A](n + 1)) head() A {
    switch v {
    case Cons(x, _): x
    }
}

// The length of the result is computed in the type. m + n rather than
// n + m follows the recursion of +, so both cases type-check by computation:
// m + 0 reduces to m, and m + (k + 1) to (m + k) + 1.
func (xs Vec[A](n)) append(ys Vec[A](m)) Vec[A](m + n) {
    switch xs {
    case Nil:        ys
    case Cons(x, t): Cons(x, t.append(ys))
    }
}

// Patterns use Vec's constructors; results use List's (list.gp). Each
// unqualified name is resolved by its expected type.
func (xs Vec[A](n)) toList() List[A] {
    switch xs {
    case Nil:        Nil
    case Cons(x, t): Cons(x, t.toList())
    }
}

theorem HeadCons(x A, xs Vec[A](n)) Vec.Cons(x, xs).head() == x {
    rfl
}

theorem (xs Vec[A](n)) LengthToList() xs.toList().length() == n {
    induction xs {
    case Nil:            rfl
    case Cons(_, t, ih): unfold Vec.toList, List.length
                         rewrite ih
    }
}
