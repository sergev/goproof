package elab

import (
	"testing"

	k "goproof/kernel"
	"goproof/syntax"
)

func TestPrint(t *testing.T) {
	env := testEnv(t)
	u := k.LParam("u")
	add := func(a, b *k.Expr) *k.Expr { return k.App(cn("Nat.Add"), a, b) }
	mul := func(a, b *k.Expr) *k.Expr { return k.App(cn("Nat.Mul"), a, b) }
	pow := func(a, b *k.Expr) *k.Expr { return k.App(cn("Nat.Pow"), a, b) }
	and := func(a, b *k.Expr) *k.Expr { return k.App(cn("And"), a, b) }
	or := func(a, b *k.Expr) *k.Expr { return k.App(cn("Or"), a, b) }
	not := func(a *k.Expr) *k.Expr { return k.App(cn("Not"), a) }
	n := k.NewLocal("n", 0, tNat)
	m := k.NewLocal("m", 0, tNat)
	a := k.NewLocal("a", 0, tProp)
	b := k.NewLocal("b", 0, tProp)
	c := k.NewLocal("c", 0, tProp)
	tests := []struct {
		e    *k.Expr
		want string
	}{
		// Universes.
		{tProp, "Prop"},
		{tType, "Type"},
		{k.Sort(k.LNum(3)), "Type(2)"},
		{k.Sort(k.LSucc(u)), "Type(u)"},
		{k.Sort(u), "Sort(u)"},
		{k.Sort(k.LSucc(k.LMax(u, k.LParam("v")))), "Type(max(u, v))"},
		{k.Sort(k.LSucc(k.LSucc(u))), "Type(u + 1)"},
		{k.Sort(k.LIMax(u, k.LZero())), "Sort(imax(u, 0))"},
		// Names and literals.
		{k.Const(k.MkName("p", "f")), "f"},
		{k.Const(k.MkName("std/nat", "Nat", "Double")), "nat.Nat.Double"},
		{k.NatLitU(42), "42"},
		{k.StrLit("a\"b\n"), `"a\"b\n"`},
		{k.App(cn("Char.OfNat"), k.NatLitU('λ')), "'λ'"},
		// Operators, with precedence and associativity.
		{add(n, mul(m, n)), "n + m*n"},
		{mul(add(n, m), n), "(n + m)*n"},
		{add(add(n, m), n), "n + m + n"},
		{add(n, add(m, n)), "n + (m + n)"},
		{pow(n, pow(m, n)), "n^m^n"},
		{pow(pow(n, m), n), "(n^m)^n"},
		{eqT(tNat, add(n, k.NatLitU(0)), n), "n + 0 == n"},
		{not(eqT(tNat, n, m)), "n != m"},
		{eqT(cn("Bool"), k.App(cn("Nat.Ble"), n, m), cn("Bool.true")), "n <= m"},
		{eqT(cn("Bool"), k.App(cn("Nat.Ble"), add(n, k.NatLitU(1)), m), cn("Bool.true")), "n < m"},
		{and(a, and(b, c)), "a && b && c"},
		{and(and(a, b), c), "(a && b) && c"},
		{or(and(a, b), c), "a && b || c"},
		{and(or(a, b), c), "(a || b) && c"},
		{not(and(a, b)), "!(a && b)"},
		{k.App(cn("Iff"), arrowT(a, b), c), "a -> b <-> c"},
		{arrowT(k.App(cn("Iff"), a, b), c), "(a <-> b) -> c"},
		{arrowT(arrowT(a, b), c), "(a -> b) -> c"},
		{arrowT(a, arrowT(b, c)), "a -> b -> c"},
		// Binders.
		{piT("n", tNat, func(n *k.Expr) *k.Expr { return eqT(tNat, n, n) }), "func(n Nat) n == n"},
		{piT("x", tNat, func(x *k.Expr) *k.Expr {
			return piT("y", tNat, func(y *k.Expr) *k.Expr { return eqT(tNat, x, y) })
		}), "func(x, y Nat) x == y"},
		{ipiT("A", tType, func(x *k.Expr) *k.Expr { return arrowT(x, x) }), "func[A Type]() A -> A"},
		{ipiT("A", tType, func(x *k.Expr) *k.Expr {
			return piT("y", x, func(y *k.Expr) *k.Expr { return arrowT(eqT(x, y, y), x) })
		}), "func[A Type](y A) y == y -> A"},
		{lamT("x", tNat, func(x *k.Expr) *k.Expr { return add(x, k.NatLitU(1)) }), "func(x Nat) { x + 1 }"},
		{k.App(cn("Exists", k.LNum(1)), tNat, lamT("x", tNat, func(x *k.Expr) *k.Expr { return eqT(tNat, x, n) })),
			"exists(x Nat) x == n"},
		// A binder that would capture a free variable is renamed.
		{piT("n", tNat, func(x *k.Expr) *k.Expr { return eqT(tNat, x, n) }), "func(n1 Nat) n1 == n"},
		// Bracket parameters need names.
		{k.Pi("", k.BImplicit, tType, tNat), "func[x Type]() Nat"},
		// Local definitions.
		{k.Let("y", tNat, n, add(k.BVar(0), k.BVar(0))), "func() { var y Nat = n; y + y }"},
		// Implicit arguments are hidden, and projections use field names.
		{k.App(cn("Eq.Refl", k.LNum(1)), tNat, n), "Eq.Refl"},
		{k.App(cn("And.Mk"), a, b, n, m), "And.Mk(n, m)"},
		{k.Proj(pn("And"), 1, n), "n.right"},
		{k.Proj(pn("And"), 0, add(n, m)), "(n + m).left"},
	}
	p := &Printer{Env: env, Pkg: "p"}
	fset := syntax.NewFileSet()
	for _, tt := range tests {
		got := p.String(tt.e)
		if got != tt.want {
			t.Errorf("got %s, want %s", got, tt.want)
		}
		if _, errs := syntax.ParseExpr(fset, "x.gp", []byte(got)); len(errs) > 0 {
			t.Errorf("%s does not parse: %s", got, errs[0].Msg)
		}
	}
	p.Explicit = true
	if got := p.String(k.App(cn("And.Mk"), a, b, n, m)); got != "And.Mk[a, b](n, m)" {
		t.Errorf("explicit: got %s", got)
	}
}
