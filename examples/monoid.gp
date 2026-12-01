package examples

// An algebraic hierarchy built with interfaces and embedding.

type Semigroup[M Type] interface {
    op(a, b M) M
    opAssoc(a, b, c M) op(op(a, b), c) == op(a, op(b, c))
}

type Monoid[M Type] interface {
    Semigroup[M]
    unit M
    unitOp(a M) op(unit, a) == a
    opUnit(a M) op(a, unit) == a
}

type CommSemigroup[M Type] interface {
    Semigroup[M]
    opComm(a, b M) op(a, b) == op(b, a)
}

// Semigroup[M] is reached through both Monoid and CommSemigroup; the two
// paths are merged into one copy.
type CommMonoid[M Type] interface {
    Monoid[M]
    CommSemigroup[M]
}

// Instances for Nat under addition, from the lemmas of nat.gp.

instance NatAddSemigroup Semigroup[Nat] {
    op:      add,
    opAssoc: AddAssoc,
}

instance NatAddMonoid Monoid[Nat] {
    Semigroup: NatAddSemigroup,
    unit:      Zero,
    unitOp:    ZeroAdd,
    opUnit:    AddZero,
}

// Only the field not already given by Monoid is listed.
instance NatAddCommMonoid CommMonoid[Nat] {
    Monoid: NatAddMonoid,
    opComm: AddComm,
}

// Lists under append (list.gp): a generic instance with no name.
instance [A Type] Monoid[List[A]] {
    Semigroup: Semigroup[List[A]]{op: List.append, opAssoc: AppendAssoc},
    unit:      Nil,
    unitOp:    func(xs) { proof { rfl } },
    opUnit:    List.AppendNil,
}

// Two instances for Bool in the same package overlap, so one of them needs
// a priority.
instance BoolAnd Semigroup[Bool] {
    op:      and,
    opAssoc: func(a, b, c) { proof { cases a; all { rfl } } },
}

@priority(50)
instance BoolOr Semigroup[Bool] {
    op:      or,
    opAssoc: func(a, b, c) { proof { cases a; all { rfl } } },
}

// Generic definitions and lemmas, for every monoid M.
var [M Monoid]

func npow(x M, n Nat) M {
    switch n {
    case Zero:    unit
    case Succ(k): op(npow(x, k), x)
    }
}

theorem UnitUnique(e M, h forall(a M) op(e, a) == a) e == unit {
    calc {
        e == op(e, unit) : opUnit(e).Symm()
        _ == unit        : h(unit)
    }
}

theorem NpowAdd(x M, m, n Nat) npow(x, add(m, n)) == op(npow(x, m), npow(x, n)) {
    induction n {
    case Zero:
        show npow(x, m) == op(npow(x, m), unit)
        rewrite opUnit(npow(x, m))
    case Succ(k, ih):
        show op(npow(x, add(m, k)), x) == op(npow(x, m), op(npow(x, k), x))
        rewrite ih, opAssoc(npow(x, m), npow(x, k), x)
    }
}

#eval npow[M: Nat](2, 3)    // 6: in the additive monoid, npow multiplies
