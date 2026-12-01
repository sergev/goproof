package examples

// Addition and multiplication on Nat, defined by structural recursion on
// the second argument, as in Peano arithmetic.

func add(m, n Nat) Nat {
    switch n {
    case Zero:    m
    case Succ(k): Succ(add(m, k))
    }
}

func mul(m, n Nat) Nat {
    switch n {
    case Zero:    Zero
    case Succ(k): add(mul(m, k), m)
    }
}

@simp
theorem AddZero(n Nat) add(n, Zero) == n {
    rfl
}

@simp
theorem ZeroAdd(n Nat) add(Zero, n) == n {
    induction n {
    case Zero:        rfl
    case Succ(k, ih): unfold add; rewrite ih
    }
}

theorem SuccAdd(m, n Nat) add(Succ(m), n) == Succ(add(m, n)) {
    induction n {
    case Zero:        rfl
    case Succ(k, ih): unfold add; rewrite ih
    }
}

theorem AddComm(m, n Nat) add(m, n) == add(n, m) {
    induction n {
    case Zero:        rewrite ZeroAdd(m)
    case Succ(k, ih): unfold add
                      rewrite SuccAdd(k, m), ih
    }
}

theorem AddAssoc(a, b, c Nat) add(add(a, b), c) == add(a, add(b, c)) {
    induction c {
    case Zero:        rfl
    case Succ(k, ih): show Nat.Succ(add(add(a, b), k)) == Nat.Succ(add(a, add(b, k)))
                      rewrite ih
    }
}

theorem ZeroMul(n Nat) mul(Zero, n) == Zero {
    induction n {
    case Zero:        rfl
    case Succ(k, ih): exact ih     // mul(Zero, Succ(k)) reduces to mul(Zero, k)
    }
}

theorem MulOne(n Nat) mul(n, Succ(Zero)) == n {
    exact ZeroAdd(n)               // mul(n, Succ(Zero)) reduces to add(Zero, n)
}

// Literals are natural numbers, and computation is definitional.
theorem AddTwoThree() add(2, 3) == 5 {
    rfl
}

// simp uses the @simp theorems above.
theorem SimpAddZero(n Nat) add(add(Zero, n), Zero) == n {
    simp
}

// Local definitions in a function body.
func cubePlusOne(n Nat) Nat {
    sq := n * n
    var cube Nat = sq * n
    cube + 1
}

// A structure with a proof field.
type Pos struct {
    n Nat
    h n > 0
}

func (p Pos) pred() Nat {
    p.n - 1
}

func onePos() Pos {
    Pos{n: 1, h: proof { decide }}
}

func twoPos() Pos {
    Pos{2, proof { decide }}
}

// An axiom, for illustration only: #axioms lists it for every theorem that
// depends on it.
axiom Fermat(n, x, y, z Nat, h n > 2, hx x > 0, hy y > 0) x^n + y^n != z^n

theorem NoCubeSum(x, y, z Nat, hx x > 0, hy y > 0) x^3 + y^3 != z^3 {
    exact Fermat(3, x, y, z, proof { decide }, hx, hy)
}

#check Nat(5)               // Nat
#check add(1)               // func(Nat) Nat: partial application
#check 'π'                  // Char
#check "proof"              // String
#reduce add(2, 3)           // 5
#eval cubePlusOne(2)        // 9
#eval 2^10                  // 1024
#eval twoPos().pred()       // 1
#print AddComm
#axioms NoCubeSum           // Fermat
