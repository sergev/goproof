// errorcheck

package p

// §6.9: recursion that never decreases.
func loop(n Nat) Nat {
	loop(n) // ERROR "cannot prove termination of loop: this call passes n unchanged"
}

// A recursive call on a larger value.
func up(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): up(Succ(Succ(k))) // ERROR "in this call, Nat.Succ\(Nat.Succ\(k\)\) is not structurally smaller than n \(tried n\)"
	}
}

// A call on a value computed from a smaller one.
func half(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): half(k - 1) // ERROR "k - 1 is not structurally smaller"
	}
}

// No parameter to recurse on.
func f(b Bool) Nat {
	f(not(b)) // ERROR "termination of f: no parameter is of an inductive type|termination"
}

// A theorem may not prove itself.
theorem Circular(n Nat) n == n {
	exact Circular(n) // ERROR "termination"
}

// The function is used without arguments.
func g(n Nat) Nat {
	switch n {
	case Zero:    0
	case Succ(k): apply(g, k) // ERROR "used here without its arguments"
	}
}

func apply(h func(n Nat) Nat, n Nat) Nat { h(n) }

// Mutual recursion that does not decrease.
func ping(n Nat) Nat { pong(n) } // ERROR "termination"

func pong(n Nat) Nat { ping(n) }

// Members of a recursive group share their universe levels.
func lenA[u Level, A Type(u)](xs List[A]) Nat {
	lenB(xs)
}

func lenB[v Level, B Type(v)](xs List[B]) Nat { lenA(xs) } // ERROR "same universe levels"

// More than 64 leaves: no leaf equations (§8.6).
func many(n Nat) Nat {
	switch n {
	case 0:      0
	case 1:      1
	case 2:      2
	case 3:      3
	case 4:      4
	case 5:      5
	case 6:      6
	case 7:      7
	case 8:      8
	case 9:      9
	case 10:     10
	case 11:     11
	case 12:     12
	case 13:     13
	case 14:     14
	case 15:     15
	case 16:     16
	case 17:     17
	case 18:     18
	case 19:     19
	case 20:     20
	case 21:     21
	case 22:     22
	case 23:     23
	case 24:     24
	case 25:     25
	case 26:     26
	case 27:     27
	case 28:     28
	case 29:     29
	case 30:     30
	case 31:     31
	case 32:     32
	case 33:     33
	case 34:     34
	case 35:     35
	case 36:     36
	case 37:     37
	case 38:     38
	case 39:     39
	case 40:     40
	case 41:     41
	case 42:     42
	case 43:     43
	case 44:     44
	case 45:     45
	case 46:     46
	case 47:     47
	case 48:     48
	case 49:     49
	case 50:     50
	case 51:     51
	case 52:     52
	case 53:     53
	case 54:     54
	case 55:     55
	case 56:     56
	case 57:     57
	case 58:     58
	case 59:     59
	case 60:     60
	case 61:     61
	case 62:     62
	case 63:     63
	case k + 64: many(k)
	}
}

func few(n Nat) Nat {
	switch n {
	case 0:      0
	case 1:      1
	case 2:      2
	case 3:      3
	case 4:      4
	case 5:      5
	case 6:      6
	case 7:      7
	case 8:      8
	case 9:      9
	case 10:     10
	case 11:     11
	case 12:     12
	case 13:     13
	case 14:     14
	case 15:     15
	case 16:     16
	case 17:     17
	case 18:     18
	case 19:     19
	case 20:     20
	case 21:     21
	case 22:     22
	case 23:     23
	case 24:     24
	case 25:     25
	case 26:     26
	case 27:     27
	case 28:     28
	case 29:     29
	case 30:     30
	case 31:     31
	case 32:     32
	case 33:     33
	case 34:     34
	case 35:     35
	case 36:     36
	case 37:     37
	case 38:     38
	case 39:     39
	case 40:     40
	case 41:     41
	case 42:     42
	case 43:     43
	case 44:     44
	case 45:     45
	case 46:     46
	case 47:     47
	case 48:     48
	case 49:     49
	case 50:     50
	case 51:     51
	case 52:     52
	case 53:     53
	case 54:     54
	case 55:     55
	case 56:     56
	case 57:     57
	case 58:     58
	case 59:     59
	case 60:     60
	case 61:     61
	case 62:     62
	case k + 63: few(k)
	}
}

theorem Many() many(0) == 0 { exact many.Eq1 } // ERROR "undefined: many.Eq1"

theorem Few() few(64) == few(1) { exact few.Eq64 }

// Past the limit, the unfolding equation is still there.
theorem ManyZero() many(0) == 0 { exact many.Unfold(0) }

// A split below the head of the body: no equations.
func under(n Nat) Nat {
	Nat.Succ(
		switch n {
		case Zero:    0
		case Succ(k): under(k)
		},
	)
}

theorem Under() under(0) == 1 { exact under.Unfold(0) } // ERROR "undefined: under.Unfold"

// A split with index equations: no equations.
type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

func last(n Nat, v Vec[Nat](n + 1)) Nat {
	switch v {
	case Cons(x, t): switch n {
		case Zero:    x
		case Succ(k): last(k, t)
		}
	}
}

theorem Last() True { exact last.Eq1 } // ERROR "undefined: last.Eq1"

// Recursion on a proof uses only the subproofs of the case.
type Tr inductive Prop {
	Leaf
	Node(l, r Tr)
}

theorem Deep(h Tr) True {
	exact switch h {
	case Leaf:                True.Intro
	case Node(Leaf, _):       True.Intro
	case Node(Node(a, _), _): Deep(a) // ERROR "subproof of the case"
	}
}
