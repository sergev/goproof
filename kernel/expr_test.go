package kernel

import "testing"

var (
	tNat  = Const(MkName("std/prelude", "Nat"))
	tZero = Const(MkName("std/prelude", "Nat", "Zero"))
	tSucc = Const(MkName("std/prelude", "Nat", "Succ"))
)

func TestExprCaches(t *testing.T) {
	x := NewFVar("x", tNat)
	e := Lam("y", BDefault, tNat, App(tSucc, BVar(0), BVar(2)))
	if e.looseRange != 2 {
		t.Errorf("looseRange = %d, want 2", e.looseRange)
	}
	if e.hasFVar || !App(e, x).hasFVar {
		t.Error("hasFVar")
	}
	if Sort(LZero()).hasLParam || !Sort(LParam("u")).hasLParam {
		t.Error("hasLParam")
	}
}

func TestExprEqual(t *testing.T) {
	a := Lam("x", BDefault, tNat, BVar(0))
	b := Lam("y", BImplicit, tNat, BVar(0))
	if !exprEqual(a, b) {
		t.Error("alpha-equivalent terms differ")
	}
	if exprEqual(a, Lam("x", BDefault, tNat, tZero)) {
		t.Error("different terms are equal")
	}
	if !exprEqual(NatLitU(5), NatLitU(5)) || exprEqual(NatLitU(5), NatLitU(6)) {
		t.Error("literals")
	}
	x, y := NewFVar("x", tNat), NewFVar("x", tNat)
	if exprEqual(x, y) {
		t.Error("distinct free variables with the same name are equal")
	}
}

func TestInstantiate(t *testing.T) {
	// (λ y. #1 y)[#0 := Succ Zero] = λ y. (Succ Zero) y
	body := Lam("y", BDefault, tNat, App(BVar(1), BVar(0)))
	got := instantiate1(body, App(tSucc, tZero))
	want := Lam("y", BDefault, tNat, App(App(tSucc, tZero), BVar(0)))
	if !exprEqual(got, want) {
		t.Errorf("got %s, want %s", got, want)
	}

	// A value with loose bound variables is lifted under binders:
	// (λ y. #1)[#0 := #5] = λ y. #6.
	got = instantiate1(Lam("y", BDefault, tNat, BVar(1)), BVar(5))
	if !exprEqual(got, Lam("y", BDefault, tNat, BVar(6))) {
		t.Errorf("capture: got %s", got)
	}

	// Higher indices are lowered: (#0 #3)[#0 := Zero] = Zero #2.
	got = instantiate1(App(BVar(0), BVar(3)), tZero)
	if !exprEqual(got, App(tZero, BVar(2))) {
		t.Errorf("lower: got %s", got)
	}

	// instantiateRev: the first value replaces the outermost binder.
	a, b := NewFVar("a", tNat), NewFVar("b", tNat)
	got = instantiateRev(App(BVar(1), BVar(0)), []*Expr{a, b})
	if !exprEqual(got, App(a, b)) {
		t.Errorf("instantiateRev: got %s", got)
	}
}

func TestAbstract(t *testing.T) {
	a, b := NewFVar("a", tNat), NewFVar("b", tNat)
	e := Lam("y", BDefault, tNat, App(a, b, BVar(0)))
	got := abstractFVars(e, []*Expr{a, b})
	want := Lam("y", BDefault, tNat, App(BVar(2), BVar(1), BVar(0)))
	if !exprEqual(got, want) {
		t.Errorf("got %s, want %s", got, want)
	}
	// Abstracting and instantiating with the same variables is the identity.
	if back := instantiateRev(got, []*Expr{a, b}); !exprEqual(back, e) {
		t.Errorf("round trip: got %s", back)
	}
}

func TestInstantiateLevelParams(t *testing.T) {
	e := Pi("A", BDefault, Sort(LParam("u")), Const(MkName("", "List"), LParam("u")))
	got := instantiateLevelParams(e, []string{"u"}, []*Level{LNum(1)})
	want := Pi("A", BDefault, Sort(LNum(1)), Const(MkName("", "List"), LNum(1)))
	if !exprEqual(got, want) || got.hasLParam {
		t.Errorf("got %s", got)
	}
}

func TestHasLooseBVar(t *testing.T) {
	e := Lam("y", BDefault, tNat, App(BVar(0), BVar(2)))
	if hasLooseBVar(e, 0) || !hasLooseBVar(e, 1) {
		t.Error("hasLooseBVar")
	}
}

func TestPrint(t *testing.T) {
	x := NewFVar("x", tNat)
	tests := []struct {
		e    *Expr
		want string
	}{
		{Sort(LZero()), "Prop"},
		{Sort(LNum(1)), "Type"},
		{Sort(LNum(3)), "Type(2)"},
		{Sort(LSucc(LParam("u"))), "Type(u)"},
		{Sort(LParam("u")), "Sort(u)"},
		{App(tSucc, App(tSucc, x)), "Nat.Succ (Nat.Succ x)"},
		{Pi("n", BDefault, tNat, tNat), "Nat → Nat"},
		{Pi("A", BImplicit, Sort(LNum(1)), Pi("a", BDefault, BVar(0), BVar(1))), "Π{A : Type}. A → A"},
		{Lam("x", BDefault, tNat, Lam("x", BDefault, tNat, App(BVar(1), BVar(0)))), "λ(x : Nat). λ(x' : Nat). x x'"},
		{Let("y", tNat, tZero, App(tSucc, BVar(0))), "let y : Nat := Nat.Zero; Nat.Succ y"},
		{Proj(MkName("", "And"), 1, x), "x.2"},
		{StrLit("a\"b"), `"a\"b"`},
		{Const(MkName("", "List"), LParam("u")), "List[u]"},
	}
	for _, tt := range tests {
		if got := tt.e.String(); got != tt.want {
			t.Errorf("got %s, want %s", got, tt.want)
		}
	}
}
