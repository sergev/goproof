package p

// Structural recursion (§6.9).

func add(m, n Nat) Nat {
	switch n {
	case Zero:    m
	case Succ(k): Nat.Succ(add(m, k))
	}
}

func mul(m, n Nat) Nat {
	switch n {
	case Zero:    Nat.Zero
	case Succ(k): add(mul(m, k), m)
	}
}

// Recursion two levels deep, on k and k + 1.
func fib(n Nat) Nat {
	switch n {
	case 0:     0
	case 1:     1
	case k + 2: fib(k) + fib(k+1)
	}
}

// Literal and n + k patterns.
func even2(n Nat) Bool {
	switch n {
	case 0:     true
	case 1:     false
	case k + 2: even2(k)
	}
}

// m varies from call to call.
func addAcc(m, n Nat) Nat {
	switch n {
	case Zero:    m
	case Succ(k): addAcc(m+1, k)
	}
}

// Recursion on the second of two values.
func beqNat(m, n Nat) Bool {
	switch m, n {
	case Zero, Zero:       true
	case Succ(i), Succ(j): beqNat(i, j)
	default:               false
	}
}

// Mutual recursion on one type.
func isEven(n Nat) Bool {
	switch n {
	case Zero:    true
	case Succ(k): isOdd(k)
	}
}

func isOdd(n Nat) Bool {
	switch n {
	case Zero:    false
	case Succ(k): isEven(k)
	}
}

// Lists, with methods.
func (xs List[Nat]) length() Nat {
	switch xs {
	case Nil:        0
	case Cons(_, t): t.length() + 1
	}
}

func (xs List[Nat]) append(ys List[Nat]) List[Nat] {
	switch xs {
	case Nil:        ys
	case Cons(h, t): Cons(h, t.append(ys))
	}
}

func (xs List[Nat]) reverse() List[Nat] {
	switch xs {
	case Nil:        Nil
	case Cons(h, t): t.reverse().append(Cons(h, Nil))
	}
}

// Inductive families: the length of the result is computed in the type.
type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

var (
	[A Type]
	[n, m Nat]
)

func (xs Vec[A](n)) append(ys Vec[A](m)) Vec[A](m + n) {
	switch xs {
	case Nil:        ys
	case Cons(x, t): Cons(x, t.append(ys))
	}
}

func (xs Vec[A](n)) toList() List[A] {
	switch xs {
	case Nil:        Nil
	case Cons(x, t): Cons(x, t.toList())
	}
}

// Mutually inductive types.
type Tree inductive {
	Node(label Nat, children Forest)
}

type Forest inductive {
	Nil
	Cons(t Tree, rest Forest)
}

func (t Tree) size() Nat {
	switch t {
	case Node(_, cs): cs.size() + 1
	}
}

func (f Forest) size() Nat {
	switch f {
	case Nil:        0
	case Cons(t, r): t.size() + r.size()
	}
}

// A recursive theorem: Ble(k + 1, k + 1) computes to Ble(k, k).
theorem LeRefl(i Nat) i <= i {
	exact switch i {
	case Zero:    Eq.Refl
	case Succ(k): LeRefl(k)
	}
}

#eval add(2, 3)
#eval mul(4, 5)
#eval fib(10)
#eval even2(7)
#eval addAcc(2, 3)
#eval beqNat(3, 3)
#eval beqNat(3, 4)
#eval isEven(10)
#eval List.Cons(1, List.Cons(2, List.Nil)).length()
#eval List.Cons(1, List.Cons(2, List.Cons(3, List.Nil))).reverse()
#eval Vec.Cons(1, Vec.Cons(2, Vec.Nil)).append(Vec.Cons(3, Vec.Nil)).toList()
#eval Tree.Node(1, Forest.Cons(Tree.Node(2, Forest.Nil), Forest.Nil)).size()
#print add

// Equations (§8.6), one per leaf of the case tree.
#check add.Eq1
#check add.Eq2
#check fib.Eq1
#check fib.Eq2
#check fib.Eq3
#check even2.Eq3
#check beqNat.Eq1
#check beqNat.Eq2
#check beqNat.Eq3
#check beqNat.Eq4
#check isOdd.Eq2
#check List.append.Eq2
#check Vec.append.Eq1
#check Vec.append.Eq2
#check Tree.size.Eq1
#check Forest.size.Eq2
#axioms add.Eq2

theorem AddSucc(a, k Nat) add(a, k+1) == Nat.Succ(add(a, k)) { exact add.Eq2 }

theorem FibStep(k Nat) fib(k + 2) == fib(k) + fib(k+1) { exact fib.Eq3 }

theorem AppendCons(x Nat, t Vec[Nat](n), ys Vec[Nat](m)) Vec.Cons(x, t).append(ys) == Vec.Cons(x, t.append(ys)) {
	exact Vec.append.Eq2
}

// Unfolding equations (§8.6).
#check add.Unfold
#check mul.Unfold
#check fib.Unfold
#check even2.Unfold
#check addAcc.Unfold
#check beqNat.Unfold
#check isEven.Unfold
#check isOdd.Unfold
#check List.length.Unfold
#check List.append.Unfold
#check List.reverse.Unfold
#check Vec.append.Unfold
#check Vec.toList.Unfold
#check Tree.size.Unfold
#check Forest.size.Unfold

theorem AddZero(a Nat) add(a, 0) == a { exact add.Unfold(a, 0) }

// A split below the head of the body: the equations split on its local.
func under(p Nat) Nat {
	Nat.Succ(
		switch p {
		case Zero:    0
		case Succ(k): under(k)
		},
	)
}

#check under.Eq1
#check under.Eq2
#check under.Unfold

theorem Under() under(0) == 1 { exact under.Unfold(0) }

func under2(a, p Nat) Nat {
	add(
		a,
		switch p {
		case Zero:    0
		case Succ(k): under2(a, k) + 1
		},
	)
}

#check under2.Eq2
#check under2.Unfold
