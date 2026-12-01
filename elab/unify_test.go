package elab

import (
	"strings"
	"testing"

	"goproof/diag"
	k "goproof/kernel"
	"goproof/syntax"
)

func lit(n uint64) *k.Expr { return k.NatLitU(n) }

func natAdd(a, b *k.Expr) *k.Expr { return k.App(cn("Nat.Add"), a, b) }

func listT(l *k.Level, a *k.Expr) *k.Expr { return k.App(cn("List", l), a) }

func TestUnify(t *testing.T) {
	e := metaElab(t)
	p := syntax.NoPos
	x := k.NewLocal("x", k.BDefault, tNat)
	type test struct {
		name string
		a, b func() *k.Expr
		ok   bool
		want func() string // the instantiated a, printed
	}
	var A, F, n, G *k.Expr
	var u *k.Level
	fresh := func() {
		e.mctx = metaCtx{}
		u = e.newLevelMeta(p, "u", "")
		A = e.newMeta(k.Sort(k.LSucc(u)), p, "A", "")
		F = e.newMeta(arrowT(tNat, tNat), p, "F", "")
		n = e.newMeta(tNat, p, "n", "")
		G = e.newMeta(arrowT(tNat, tNat), p, "G", "")
	}
	tests := []test{
		{"assign", func() *k.Expr { return n }, func() *k.Expr { return lit(3) }, true, nil},
		{"levels and arguments", func() *k.Expr { return listT(u, A) }, func() *k.Expr { return listT(k.LZero(), tNat) }, true, nil},
		{"pattern", func() *k.Expr { return k.App(F, x) }, func() *k.Expr { return k.App(cn("Nat.Succ"), x) }, true,
			func() string { return e.str(e.instantiate(F)) }},
		{"η", func() *k.Expr { return lamT("y", tNat, func(y *k.Expr) *k.Expr { return k.App(G, y) }) },
			func() *k.Expr { return cn("Nat.Succ") }, true, func() string { return e.str(e.instantiate(G)) }},
		{"occurs", func() *k.Expr { return k.App(F, x) }, func() *k.Expr { return k.App(cn("Nat.Succ"), k.App(F, x)) }, false, nil},
		{"scope", func() *k.Expr { return n }, func() *k.Expr { return x }, false, nil},
		{"rigid", func() *k.Expr { return listT(u, A) }, func() *k.Expr { return tNat }, false, nil},
		{"constants", func() *k.Expr { return tNat }, func() *k.Expr { return cn("Bool") }, false, nil},
		{"literal arithmetic", func() *k.Expr { return natAdd(n, lit(1)) }, func() *k.Expr { return lit(3) }, true,
			func() string { return e.str(e.instantiate(n)) }},
		{"undo", func() *k.Expr { return eqT(tNat, n, lit(0)) }, func() *k.Expr { return eqT(tNat, lit(1), lit(1)) }, false,
			func() string { return e.str(e.instantiate(n)) }},
		{"proof irrelevance", func() *k.Expr { return k.NewLocal("h", k.BDefault, cn("True")) },
			func() *k.Expr { return cn("True.Intro") }, true, nil},
	}
	wants := map[string]string{
		"pattern":            "func(x Nat) { Nat.Succ(x) }",
		"η":                  "func(y Nat) { Nat.Succ(y) }",
		"literal arithmetic": "2",
		"undo":               "?n",
	}
	for _, tt := range tests {
		fresh()
		ok := true
		if !e.protect(func() { ok = e.unify(p, tt.a(), tt.b()) }) {
			t.Errorf("%s: failed with an error", tt.name)
			continue
		}
		if ok != tt.ok {
			t.Errorf("%s: unify = %v", tt.name, ok)
			continue
		}
		if len(e.mctx.postponed) > 0 {
			t.Errorf("%s: postponed %d", tt.name, len(e.mctx.postponed))
		}
		if tt.want != nil {
			if got := tt.want(); got != wants[tt.name] {
				t.Errorf("%s: got %s, want %s", tt.name, got, wants[tt.name])
			}
		}
	}
	// The levels and arguments test assigns both.
	fresh()
	e.unify(p, listT(u, A), listT(k.LZero(), tNat))
	if e.str(e.instantiate(A)) != "Nat" || e.c.printer.Level(e.instLevel(u)) != "0" {
		t.Errorf("A = %s, u = %s", e.str(e.instantiate(A)), e.c.printer.Level(e.instLevel(u)))
	}
}

func TestUnifyLevels(t *testing.T) {
	e := metaElab(t)
	p := syntax.NoPos
	v := k.LParam("v")
	u := e.newLevelMeta(p, "u", "")
	if !e.unify(p, k.Sort(k.LSucc(u)), k.Sort(k.LMax(k.LNum(2), k.LSucc(v)))) {
		t.Fatal("Sort(?u + 1) =?= Sort(max(2, v + 1))")
	}
	if got := e.c.printer.Level(e.instLevel(u)); got != "max(1, v)" {
		t.Errorf("?u = %s", got)
	}
	w := e.newLevelMeta(p, "w", "")
	if e.unify(p, k.Sort(k.LSucc(w)), k.Sort(k.LZero())) && len(e.mctx.postponed) == 0 {
		t.Error("Sort(?w + 1) =?= Prop solved")
	}
	e.mctx.postponed = nil
	// max(?w, 1) waits for ?w.
	if !e.unify(p, k.Sort(k.LMax(w, k.LNum(1))), k.Sort(k.LNum(1))) || len(e.mctx.postponed) != 1 {
		t.Fatalf("max(?w, 1) =?= 1: postponed %d", len(e.mctx.postponed))
	}
	if !e.unifyLevels(p, w, k.LZero()) || len(e.mctx.postponed) != 0 {
		t.Errorf("?w := 0 did not wake the constraint: %d", len(e.mctx.postponed))
	}
}

func TestUnifyPostponed(t *testing.T) {
	fset := syntax.NewFileSet()
	diags := diag.NewList(fset)
	e := newTestElab(fset, testEnv(t), diags)
	p := syntax.NoPos
	n := e.newMeta(tNat, p, "n", "")
	// 1 + ?n is stuck on ?n.
	if !e.unify(p, natAdd(lit(1), n), lit(3)) || len(e.mctx.postponed) != 1 {
		t.Fatalf("not postponed: %d", len(e.mctx.postponed))
	}
	if !e.unify(p, n, lit(2)) || len(e.mctx.postponed) != 0 {
		t.Fatalf("not woken: %d", len(e.mctx.postponed))
	}
	// A postponed problem that fails is reported when it wakes.
	m := e.newMeta(tNat, p, "m", "")
	e.unify(p, natAdd(lit(1), m), lit(3))
	if e.protect(func() { e.unify(p, m, lit(5)) }) {
		t.Fatal("no error")
	}
	if ds := diags.Diagnostics(); len(ds) != 1 || ds[0].Msg != "type mismatch" || !strings.Contains(ds[0].Notes[1].Msg, "3") {
		t.Errorf("diagnostics: %v", ds)
	}
	// One left at the end is an error.
	e.mctx = metaCtx{}
	q := e.newMeta(tNat, p, "q", "")
	e.unify(p, natAdd(lit(1), q), lit(3))
	if e.protect(e.solvePostponed) {
		t.Error("solvePostponed: no error")
	}
}
