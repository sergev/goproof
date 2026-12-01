package elab

import (
	"testing"

	"goproof/diag"
	k "goproof/kernel"
	"goproof/syntax"
)

func metaElab(t *testing.T) *elab {
	t.Helper()
	fset := syntax.NewFileSet()
	return newTestElab(fset, testEnv(t), diag.NewList(fset))
}

func TestMetaInstantiate(t *testing.T) {
	e := metaElab(t)
	A := e.newMeta(tType, syntax.NoPos, "A", "the implicit argument A of Nil")
	nilA := k.App(cn("List.Nil", k.LZero()), A)
	if got := e.str(k.App(cn("List", k.LZero()), A)); got != "List[?A]" {
		t.Errorf("print = %s", got)
	}
	if !e.hasMeta(nilA) || len(e.metas(nilA)) != 1 {
		t.Errorf("metas(%s) = %v", e.str(nilA), e.metas(nilA))
	}
	e.assign(e.metaOf(A), tNat)
	if got := e.instantiate(nilA); !k.Equal(got, k.App(cn("List.Nil", k.LZero()), tNat)) {
		t.Errorf("instantiate = %s", e.str(got))
	}
	if e.hasMeta(nilA) {
		t.Error("assigned metavariable counts as unassigned")
	}

	// Levels.
	u := e.newLevelMeta(syntax.NoPos, "u", "universe level u of List")
	s := k.Sort(k.LSucc(u))
	if len(e.levelMetas(s)) != 1 || e.str(s) != "Type(?u)" {
		t.Errorf("levelMetas: %s", e.str(s))
	}
	e.assignLevel(e.levelMetaOf(u), k.LZero())
	if got := e.instantiate(s); !k.Equal(got, tType) {
		t.Errorf("instantiate level = %s", e.str(got))
	}

	// An assigned function is β-reduced at the head.
	F := e.newMeta(k.Pi("_", k.BDefault, tNat, tNat), syntax.NoPos, "F", "the hole")
	e.assign(e.metaOf(F), bindT(k.KLam, k.BDefault, "y", tNat, func(y *k.Expr) *k.Expr { return k.App(cn("Nat.Succ"), y) }))
	zero := cn("Nat.Zero")
	if got := e.instantiate(k.App(F, zero)); !k.Equal(got, k.App(cn("Nat.Succ"), zero)) {
		t.Errorf("instantiate F(0) = %s", e.str(got))
	}
}

func TestMetaRaise(t *testing.T) {
	e := metaElab(t)
	x := k.NewLocal("x", k.BDefault, tNat)
	e.push("x", x)
	m := e.newMeta(tNat, syntax.NoPos, "m", "the hole")
	e.pop(1)
	lam := e.lamOver([]*k.Expr{x}, m)
	// λx. ?m becomes λx. ?m'(x), with ?m' : Nat -> Nat outside x.
	if got := e.str(lam); got != "func(x Nat) { ?m(x) }" {
		t.Errorf("raised = %s", got)
	}
	ms := e.metas(lam)
	if len(ms) != 1 || len(ms[0].ctx) != 0 || e.str(ms[0].fvar.Type()) != "Nat -> Nat" {
		t.Fatalf("metas = %v", ms)
	}
	// Solving ?m in the scope of x still works through ?m'.
	if v := e.metaOf(m).val; v == nil {
		t.Fatal("?m not assigned")
	}
	e.assign(ms[0], bindT(k.KLam, k.BDefault, "y", tNat, func(y *k.Expr) *k.Expr { return k.App(cn("Nat.Succ"), y) }))
	if got := e.str(e.instantiate(lam)); got != "func(x Nat) { Nat.Succ(x) }" {
		t.Errorf("solved = %s", got)
	}

	// A let-bound local is replaced by its value.
	y := k.NewLetFVar("y", tNat, cn("Nat.Zero"))
	e.push("y", y)
	n := e.newMeta(k.App(cn("Eq", k.LNum(1)), tNat, y, y), syntax.NoPos, "n", "the hole")
	e.pop(1)
	let := e.lamOver([]*k.Expr{y}, n)
	ns := e.metas(let)
	if len(ns) != 1 || e.str(ns[0].fvar.Type()) != "Nat.Zero == Nat.Zero" {
		t.Errorf("let: %s, metas %v", e.str(let), ns)
	}

	// A metavariable in the type of a parameter is raised over the
	// parameters before it.
	a := k.NewLocal("a", k.BDefault, tType)
	e.push("a", a)
	T := e.newMeta(tType, syntax.NoPos, "T", "the type of b")
	b := k.NewLocal("b", k.BDefault, T)
	e.push("b", b)
	e.pop(2)
	pi := e.piOver([]*k.Expr{a, b}, tNat)
	if got := e.str(pi); got != "func(a Type) ?T(a) -> Nat" {
		t.Errorf("binder type: %s", got)
	}
	forEachExpr(pi, func(x *k.Expr) bool {
		if x.Kind() == k.KFVar && e.metaOf(x) == nil {
			t.Errorf("free variable %s left in %s", x.Name(), e.str(pi))
		}
		return x.HasFVar()
	})
}
