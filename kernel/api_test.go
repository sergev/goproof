package kernel

import (
	"math/big"
	"testing"
)

func TestAPIAccessors(t *testing.T) {
	x := NewLocal("x", BImplicit, nat)
	if x.Kind() != KFVar || x.Name() != "x" || x.Info() != BImplicit || x.Type() != nat || x.Value() != nil {
		t.Error("free variable accessors")
	}
	e := Pi("y", BDefault, nat, App(succ, BVar(0)))
	if e.Name() != "y" || e.Type() != nat || e.Body().Fn() != succ || e.Body().Arg().Index() != 0 {
		t.Error("binder accessors")
	}
	if !e.Body().HasLooseBVars() || e.HasLooseBVars() || !e.Body().HasLooseBVar(0) {
		t.Error("loose bound variables")
	}
	c := cn("Eq", LParam("u"))
	if c.ConstName() != nm("Eq") || len(c.Levels()) != 1 || !c.HasLevelParam() {
		t.Error("constant accessors")
	}
	if NatLitU(7).Nat().Int64() != 7 || StrLit("s").Str() != "s" {
		t.Error("literals")
	}
	l := LMax(LSucc(LParam("u")), LZero())
	a, b := l.Args()
	if l.Kind() != LevelMax || a.Kind() != LevelSucc || b.Kind() != LevelZero {
		t.Error("level kinds")
	}
	if base, n := a.Offset(); base.ParamName() != "u" || n != 1 {
		t.Error("level offset")
	}
	if !LevelEquiv(NormalizeLevel(l), LSucc(LParam("u"))) || !LevelGeq(l, LParam("u")) {
		t.Error("level comparison")
	}
}

func TestAPIBinding(t *testing.T) {
	x := NewLocal("x", BImplicit, nat)
	y := NewLetFVar("y", nat, App(succ, x))
	body := App(succ, y)
	lam := LamOver([]*Expr{x, y}, body)
	want := Lam("x", BImplicit, nat, Let("y", nat, App(succ, BVar(0)), App(succ, BVar(0))))
	if !Equal(lam, want) || lam.Info() != BImplicit {
		t.Errorf("LamOver = %s, want %s", lam, want)
	}
	pi := PiOver([]*Expr{x}, App(succ, x))
	if pi.Kind() != KPi || !Equal(Instantiate(pi.Body(), zero), App(succ, zero)) {
		t.Errorf("PiOver = %s", pi)
	}
	if got := Abstract(App(succ, x), x); !Equal(got, App(succ, BVar(0))) {
		t.Errorf("Abstract = %s", got)
	}
	f, args := AppArgs(App(succ, zero))
	if f != succ || len(args) != 1 {
		t.Error("AppArgs")
	}
}

func TestTypeChecker(t *testing.T) {
	env := preludeEnv(t)
	u := LParam("u")
	tc := env.NewTypeChecker([]string{"u"})
	a := NewLocal("A", BImplicit, Sort(u))
	x := NewLocal("x", BDefault, a)
	ty, err := tc.Infer(App(cn("Eq.Refl", u), a, x))
	if err != nil {
		t.Fatal(err)
	}
	if !Equal(ty, eq(a, x, x, u)) {
		t.Errorf("Infer = %s", ty)
	}
	if _, err := tc.Infer(App(cn("Eq.Refl", LParam("v")), a, x)); err == nil {
		t.Error("undeclared level parameter accepted")
	}
	if _, err := tc.Infer(App(x, x)); err == nil {
		t.Error("ill-typed application accepted")
	}
	let := NewLetFVar("n", nat, App(succ, zero))
	if r, err := tc.WHNF(let); err != nil || !Equal(r, App(succ, zero)) {
		t.Errorf("WHNF = %v, %v", r, err)
	}
	if ok, err := tc.IsDefEq(let, App(succ, zero)); err != nil || !ok {
		t.Errorf("IsDefEq = %v, %v", ok, err)
	}
	if ok, _ := tc.IsDefEq(let, zero); ok {
		t.Error("IsDefEq: different terms are equal")
	}
	if r, err := tc.WHNFCore(let); err != nil || !Equal(r, App(succ, zero)) {
		t.Errorf("WHNFCore = %v, %v", r, err)
	}
	p := NewLocal("p", BDefault, true_)
	if ty, err := tc.InferOnly(p); err != nil || ty != true_ {
		t.Errorf("InferOnly = %v, %v", ty, err)
	}
	if r, err := tc.Reduce(Lam("z", BDefault, nat, let)); err != nil || !Equal(r, Lam("z", BDefault, nat, App(succ, zero))) {
		t.Errorf("Reduce = %v, %v", r, err)
	}
}

func TestDeclInfo(t *testing.T) {
	env := preludeEnv(t)
	must(t, env.AddInductive(nil, 1, []IndType{vecType()}))
	d, _ := env.Lookup(nm("Vec"))
	ii, ok := d.Inductive()
	if !ok || ii.NumParams != 1 || ii.NumIndices != 1 || len(ii.Ctors) != 2 || !ii.IsRec || ii.IsStruct {
		t.Errorf("Vec: %+v", ii)
	}
	d, _ = env.Lookup(nm("And"))
	if ii, _ := d.Inductive(); !ii.IsStruct {
		t.Errorf("And: %+v", ii)
	}
	d, _ = env.Lookup(nm("Vec", "Cons"))
	ci, ok := d.Ctor()
	if !ok || ci.Induct != nm("Vec") || ci.Index != 1 || ci.NumParams != 1 || ci.NumFields != 3 {
		t.Errorf("Vec.Cons: %+v", ci)
	}
	d, _ = env.Lookup(nm("Vec", "Rec"))
	ri, ok := d.Rec()
	if !ok || ri.NumParams != 1 || ri.NumMotives != 1 || ri.NumMinors != 2 || ri.NumIndices != 1 || ri.Major != 5 {
		t.Errorf("Vec.Rec: %+v", ri)
	}
	if _, ok := d.Inductive(); ok {
		t.Error("an eliminator is an inductive type")
	}
}

func TestUnfold(t *testing.T) {
	env := natEnv(t)
	tc := env.NewTypeChecker(nil)
	two := NatLit(big.NewInt(2))
	add := App(cn("Nat.Add"), two, two)
	if r, err := tc.WHNFCore(add); err != nil || r != add {
		t.Errorf("WHNFCore unfolded: %v, %v", r, err)
	}
	if r, err := tc.Unfold(add); err != nil || !Equal(r, NatLit(big.NewInt(4))) {
		t.Errorf("Unfold literal = %v, %v", r, err)
	}
	m := NewLocal("m", BDefault, nat)
	must(t, env.AddDefinition(nm("double"), nil, arrow(nat, nat),
		Lam("n", BDefault, nat, App(cn("Nat.Add"), BVar(0), BVar(0)))))
	r, err := tc.Unfold(App(cn("double"), m))
	if err == nil && r != nil {
		r, err = tc.WHNFCore(r)
	}
	if err != nil || !Equal(r, App(cn("Nat.Add"), m, m)) {
		t.Errorf("Unfold definition = %v, %v", r, err)
	}
	if r, err := tc.Unfold(m); err != nil || r != nil {
		t.Errorf("Unfold variable = %v, %v", r, err)
	}
	add2, _ := env.Lookup(nm("Nat", "Add"))
	d, _ := env.Lookup(nm("double"))
	if d.Height() != add2.Height()+1 {
		t.Errorf("Height = %d, Nat.Add %d", d.Height(), add2.Height())
	}
}
