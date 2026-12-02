package kernel

import (
	"math/big"
	"testing"
)

func natEnv(t *testing.T) *Env {
	t.Helper()
	env := NewEnv()
	must(t, env.InitNat())
	return env
}

// ctorNum returns n as Succ(…Succ(Zero)).
func ctorNum(n int) *Expr {
	e := zero
	for range n {
		e = app(succ, e)
	}
	return e
}

// ctorValue counts the Succs of a constructor numeral, or returns -1.
func ctorValue(e *Expr) int {
	n := 0
	for {
		switch {
		case e.kind == KConst && e.cname == natZero:
			return n
		case e.kind == KApp && e.fn.kind == KConst && e.fn.cname == natSucc:
			n++
			e = e.arg
		default:
			return -1
		}
	}
}

func TestRecursorTypes(t *testing.T) {
	env := preludeEnv(t)
	must(t, env.AddInductive(nil, 0, evenOdd()))
	tests := map[string]string{
		"Nat.Rec": "Π{motive : Nat → Sort(u)}. motive Nat.Zero → (Π(x : Nat). motive x → motive (Nat.Succ x)) → Π(t : Nat). motive t",
		"Or.Rec":  "Π{x : Prop}. Π{x' : Prop}. Π{motive : Or x x' → Prop}. (Π(x'' : x). motive (Or.Inl x x' x'')) → (Π(x'' : x'). motive (Or.Inr x x' x'')) → Π(t : Or x x'). motive t",
	}
	for name, want := range tests {
		d, ok := env.Lookup(nm(splitDots(name)...))
		if !ok {
			t.Fatalf("%s missing", name)
		}
		if got := d.Type().String(); got != want {
			t.Errorf("%s:\n got  %s\n want %s", name, got, want)
		}
	}
	// Large elimination only for subsingletons (spec §8.4).
	large := map[string]bool{
		"Nat": true, "Bool": true, "True": true, "False": true, "Eq": true, "And": true,
		"Or": false, "Exists": false, "Even": false, "Odd": false,
	}
	for name, want := range large {
		d, _ := env.Lookup(nm(name, "Rec"))
		if got := len(d.lparams) > len(env.decls[nm(name)].lparams); got != want {
			t.Errorf("%s.Rec large elimination = %v", name, got)
		}
	}
	even, _ := env.Lookup(nm("Even", "Rec"))
	if even.rec.nmotives != 2 || even.rec.nminors != 3 {
		t.Errorf("Even.Rec: %d motives, %d minors", even.rec.nmotives, even.rec.nminors)
	}
	eqRec, _ := env.Lookup(nm("Eq", "Rec"))
	if !eqRec.rec.k {
		t.Error("Eq.Rec is K-like")
	}
}

func TestNatLiterals(t *testing.T) {
	env := natEnv(t)
	op := func(name string) *Expr { return Const(natName.Append(name)) }
	got, err := env.Reduce(app(op("Add"), NatLitU(2), NatLitU(3)))
	must(t, err)
	if !exprEqual(got, NatLitU(5)) {
		t.Errorf("2 + 3 = %s", got)
	}
	// Large literals compute with big integers.
	two := big.NewInt(2)
	want := new(big.Int).Exp(two, big.NewInt(1000), nil)
	got, err = env.Reduce(app(op("Pow"), NatLitU(2), NatLitU(1000)))
	must(t, err)
	if got.kind != KNatLit || got.nat.Cmp(want) != 0 {
		t.Errorf("2^1000 = %s", got)
	}
	ty, err := env.Infer(NatLitU(7))
	must(t, err)
	if !exprEqual(ty, nat) {
		t.Errorf("type of 7 = %s", ty)
	}
	c := newChecker(env, Name{}, nil)
	x := NewFVar("x", nat)
	eqs := []struct{ a, b *Expr }{
		{NatLitU(3), ctorNum(3)},
		{app(op("Add"), x, NatLitU(0)), x},
		{app(op("Add"), x, NatLitU(2)), app(succ, app(succ, x))},
		{app(succ, NatLitU(4)), NatLitU(5)},
	}
	for _, e := range eqs {
		if !c.isDefEq(e.a, e.b) {
			t.Errorf("%s ≢ %s", e.a, e.b)
		}
	}
	if c.isDefEq(NatLitU(3), ctorNum(4)) {
		t.Error("3 ≡ 4")
	}
}

// TestNatOpsAgree checks that literal arithmetic agrees with the kernel's
// definitions of the operations.
func TestNatOpsAgree(t *testing.T) {
	env := natEnv(t)
	for name, f := range natBinOps {
		for a := 0; a <= 5; a++ {
			for b := 0; b <= 4; b++ {
				lit := f(big.NewInt(int64(a)), big.NewInt(int64(b)))
				c := newChecker(env, Name{}, nil)
				c.noNatOps = true
				got := c.reduceFull(app(Const(name), ctorNum(a), ctorNum(b)))
				var ok bool
				if lit.kind == KNatLit {
					ok = int64(ctorValue(got)) == lit.nat.Int64()
				} else {
					ok = exprEqual(got, lit)
				}
				if !ok {
					t.Errorf("%s %d %d: definition gives %s, literal %s", name.Last(), a, b, got, lit)
				}
			}
		}
	}
}

func TestIota(t *testing.T) {
	env := preludeEnv(t)
	u := LParam("u")
	must(t, env.AddInductive([]string{"u"}, 1, []IndType{listType(u)}))
	// length : List Nat → Nat by List.Rec.
	listN := app(cn("List", LZero()), nat)
	length := lam("xs", listN, func(xs *Expr) *Expr {
		return app(cn("List.Rec", LNum(1), LZero()), nat,
			lam("_", listN, func(*Expr) *Expr { return nat }),
			zero,
			lam("h", nat, func(*Expr) *Expr {
				return lam("t", listN, func(*Expr) *Expr {
					return lam("ih", nat, func(ih *Expr) *Expr { return app(succ, ih) })
				})
			}),
			xs)
	})
	must(t, env.AddDefinition(nm("length"), nil, arrow(listN, nat), length))
	cons := func(x, xs *Expr) *Expr { return app(cn("List.Cons", LZero()), nat, x, xs) }
	l := cons(zero, cons(zero, cons(zero, app(cn("List.Nil", LZero()), nat))))
	got, err := env.Reduce(app(cn("length"), l))
	must(t, err)
	if ctorValue(got) != 3 {
		t.Errorf("length = %s", got)
	}
}

func TestKReduction(t *testing.T) {
	env := preludeEnv(t)
	// h : Eq Nat Zero Zero is an axiom, not Eq.Refl, yet Eq.Rec reduces on it.
	must(t, env.AddAxiom(nm("h"), nil, eq(nat, zero, zero, LNum(1))))
	motive := lam("b", nat, func(b *Expr) *Expr {
		return lam("_", eq(nat, zero, b, LNum(1)), func(*Expr) *Expr { return nat })
	})
	e := app(cn("Eq.Rec", LNum(1), LNum(1)), nat, zero, motive, app(succ, zero), zero, cn("h"))
	got, err := env.Reduce(e)
	must(t, err)
	if ctorValue(got) != 1 {
		t.Errorf("Eq.Rec on an axiom = %s", got)
	}
}

func TestEliminationRestriction(t *testing.T) {
	// The kernel case of examples/testdata/errors/elim.gp: a proof of an existential
	// cannot be eliminated into Nat.
	env := preludeEnv(t)
	ex := app(cn("Exists", LNum(1)), nat, lam("n", nat, func(*Expr) *Expr { return true_ }))
	witness := lam("h", ex, func(h *Expr) *Expr {
		return app(cn("Exists.Rec", LNum(1)), nat, lam("n", nat, func(*Expr) *Expr { return true_ }),
			lam("_", ex, func(*Expr) *Expr { return nat }),
			lam("w", nat, func(w *Expr) *Expr {
				return lam("_", true_, func(*Expr) *Expr { return w })
			}),
			h)
	})
	mustFail(t, env.AddDefinition(nm("witness"), nil, arrow(ex, nat), witness), "wrong type")
}

// TestNoReductionBlowup is a regression test for exponential reduction
// found by fuzzing: whnf re-reduced terms it had already reduced.
func TestNoReductionBlowup(t *testing.T) {
	env := natEnv(t)
	c := newChecker(env, Name{}, nil)
	c.noNatOps = true // force unfolding through Nat.Rec
	mul := Const(natName.Append("Mul"))
	if got := c.whnf(app(mul, zero, NatLitU(2000))); !exprEqual(got, zero) {
		t.Errorf("0 * 2000 = %s", got)
	}
	// With literal arithmetic, Zero counts as 0.
	c = newChecker(env, Name{}, nil)
	if got := c.whnf(app(mul, app(mul, zero, NatLitU(48)), NatLitU(48))); !exprEqual(got, NatLitU(0)) {
		t.Errorf("(0 * 48) * 48 = %s", got)
	}
}

// accEnv adds Acc, accessibility, to the test prelude:
//
//	Acc[A Type, r A → A → Prop] inductive(x A) Prop {
//		Intro(x A, h Π(y A). r(y, x) → Acc(y)) : Acc(x)
//	}
func accEnv(t *testing.T) *Env {
	t.Helper()
	env := preludeEnv(t)
	acc := func(a, r, x *Expr) *Expr { return app(cn("Acc"), a, r, x) }
	must(t, env.AddInductive(nil, 2, []IndType{{nm("Acc"),
		pi("A", typ, func(a *Expr) *Expr {
			return pi("r", arrow(a, arrow(a, prop)), func(*Expr) *Expr { return arrow(a, prop) })
		}),
		[]Ctor{{nm("Acc", "Intro"),
			ipi("A", typ, func(a *Expr) *Expr {
				return ipi("r", arrow(a, arrow(a, prop)), func(r *Expr) *Expr {
					return pi("x", a, func(x *Expr) *Expr {
						return pi("h", pi("y", a, func(y *Expr) *Expr { return arrow(app(r, y, x), acc(a, r, y)) }),
							func(*Expr) *Expr { return acc(a, r, x) })
					})
				})
			})}}}}))
	return env
}

// TestAccUnfoldsTheorems checks that Acc.Rec reduces on a proof that is a
// theorem, by unfolding it, but not on an axiom (spec §8.2).
func TestAccUnfoldsTheorems(t *testing.T) {
	env := accEnv(t)
	// The empty relation: every value is accessible.
	empty := lam("a", nat, func(*Expr) *Expr { return lam("b", nat, func(*Expr) *Expr { return false_ }) })
	accTy := pi("x", nat, func(x *Expr) *Expr { return app(cn("Acc"), nat, empty, x) })
	proof := lam("x", nat, func(x *Expr) *Expr {
		return app(cn("Acc.Intro"), nat, empty, x, lam("y", nat, func(y *Expr) *Expr {
			return lam("h", app(empty, y, x), func(h *Expr) *Expr {
				return app(cn("False.Rec", LZero()), lam("_", false_, func(*Expr) *Expr { return app(cn("Acc"), nat, empty, y) }), h)
			})
		}))
	})
	must(t, env.AddTheorem(nm("accAll"), nil, accTy, proof))
	must(t, env.AddAxiom(nm("accAx"), nil, accTy))
	motive := lam("x", nat, func(x *Expr) *Expr {
		return lam("_", app(cn("Acc"), nat, empty, x), func(*Expr) *Expr { return nat })
	})
	minor := lam("x", nat, func(x *Expr) *Expr {
		return lam("h", pi("y", nat, func(y *Expr) *Expr { return arrow(app(empty, y, x), app(cn("Acc"), nat, empty, y)) }), func(h *Expr) *Expr {
			return lam("ih", pi("y", nat, func(y *Expr) *Expr {
				return pi("hy", app(empty, y, x), func(hy *Expr) *Expr { return app(motive, y, app(h, y, hy)) })
			}), func(*Expr) *Expr { return app(succ, zero) })
		})
	})
	rec := func(p *Expr) *Expr { return app(cn("Acc.Rec", LNum(1)), nat, empty, motive, minor, zero, app(p, zero)) }
	got, err := env.Reduce(rec(cn("accAll")))
	must(t, err)
	if ctorValue(got) != 1 {
		t.Errorf("Acc.Rec on a theorem = %s", got)
	}
	// Through a theorem that is a field of a definition, as WellFounded is
	// of an instance: W.f(Box.w(box)), with box := Box.Mk(wAll) and
	// the theorem wAll := W.Mk(accAll).
	must(t, env.AddInductive(nil, 0, []IndType{{nm("W"), prop, []Ctor{{nm("W", "Mk"), arrow(accTy, cn("W"))}}}}))
	must(t, env.AddTheorem(nm("wAll"), nil, cn("W"), app(cn("W.Mk"), cn("accAll"))))
	must(t, env.AddInductive(nil, 0, []IndType{{nm("Box"), typ, []Ctor{{nm("Box", "Mk"), arrow(cn("W"), cn("Box"))}}}}))
	must(t, env.AddDefinition(nm("box"), nil, cn("Box"), app(cn("Box.Mk"), cn("wAll"))))
	got, err = env.Reduce(rec(Proj(nm("W"), 0, Proj(nm("Box"), 0, cn("box")))))
	must(t, err)
	if ctorValue(got) != 1 {
		t.Errorf("Acc.Rec on a field of a definition = %s", got)
	}
	got, err = env.Reduce(rec(cn("accAx")))
	must(t, err)
	if f, _ := appArgs(got); f.kind != KConst || f.cname != nm("Acc", "Rec") {
		t.Errorf("Acc.Rec on an axiom = %s, want it stuck", got)
	}
}
