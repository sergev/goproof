package elab

import (
	"fmt"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

// elabString elaborates the expression src with the level parameters
// lparams in scope. It returns the term and its type, printed, and the
// diagnostics, as "line:col: msg; note; note".
func elabString(t *testing.T, src string, lparams ...string) (string, string, []string) {
	t.Helper()
	env := testEnv(t)
	fset := syntax.NewFileSet()
	x, errs := syntax.ParseExpr(fset, "x.gp", []byte(src))
	if len(errs) > 0 {
		t.Fatalf("%s: %s", src, errs[0].Msg)
	}
	diags := diag.NewList(fset)
	e := newTestElab(fset, env, diags, lparams...)
	c := e.c
	var term, ty string
	e.protect(func() {
		ts := e.finish(e.elab(x, nil))
		tm, tt := ts[0], ts[1]
		// The kernel must accept what the elaborator built.
		kt, err := env.NewTypeChecker(lparams).Infer(tm)
		if err != nil {
			t.Fatalf("%s: kernel: %v", src, err)
		}
		if ok, _ := e.tc.IsDefEq(kt, tt); !ok {
			t.Fatalf("%s: type %s, kernel says %s", src, c.printer.String(tt), c.printer.String(kt))
		}
		term, ty = c.printer.String(tm), c.printer.String(tt)
	})
	var out []string
	for _, d := range diags.Diagnostics() {
		p := fset.Position(d.Pos)
		m := fmt.Sprintf("%d:%d: %s", p.Line, p.Column, d.Msg)
		for _, n := range d.Notes {
			m += "; " + n.Msg
		}
		out = append(out, m)
	}
	return term, ty, out
}

func TestElab(t *testing.T) {
	tests := []struct{ src, term, ty string }{
		{"Prop", "Prop", "Type"},
		{"Type(2)", "Type(2)", "Type(3)"},
		{"Sort(u + 1)", "Type(u)", "Type(u + 1)"},
		{"Sort(max(u, 1))", "Sort(max(u, 1))", "Type(max(u, 1))"},
		{"Nat -> Nat -> Prop", "Nat -> Nat -> Prop", "Type"},
		{"func(n Nat) Nat", "Nat -> Nat", "Type"},
		{"func(A Type, x A) A", "func(A Type) A -> A", "Type(1)"},
		{"forall(n Nat) Eq[Nat](n, n)", "func(n Nat) n == n", "Prop"},
		{"func(x Nat) { Nat.Succ(x) }", "func(x Nat) { Nat.Succ(x) }", "Nat -> Nat"},
		{"func(n Nat) { Eq.Refl[Nat, n] }", "func(n Nat) { Eq.Refl }", "func(n Nat) n == n"},
		{"func(n Nat) { Eq.Refl[A: Nat, x: n] }", "func(n Nat) { Eq.Refl }", "func(n Nat) n == n"},
		{"func(x Nat) { y := Nat.Add(x, x); var z Nat = y; z }",
			"func(x Nat) { var y Nat = x + x; var z Nat = y; z }",
			"func(x Nat) func() { var y Nat = x + x; var z Nat = y; Nat }"},
		{"func(f func(Nat) Nat) { f(Nat.Zero) }", "func(f Nat -> Nat) { f(Nat.Zero) }", "(Nat -> Nat) -> Nat"},
		// Partial application, and f() as f.
		{"Nat.Add(Nat.Zero)", "Nat.Add(Nat.Zero)", "Nat -> Nat"},
		{"Nat.Zero()", "Nat.Zero", "Nat"},
		// Level arguments: inferred from a universe, or given.
		{"List[Nat]", "List[Nat]", "Type"},
		{"List[Type]", "List[Type]", "Type(1)"},
		{"List.Cons[Nat](Nat.Zero, List.Nil[Nat])", "List.Cons(Nat.Zero, List.Nil)", "List[Nat]"},
		{"List[u: 0, A: Nat]", "List[Nat]", "Type"},
		// Conversion.
		{"Nat(Nat.Zero)", "Nat.Zero", "Nat"},
		{"func(A Type, a A) { A(a) }", "func(A Type, a A) { a }", "func(A Type) A -> A"},
		// A function literal takes its parameter types from the expected type.
		{"func(f func(Nat -> Nat) Nat) { f(func(x) { x }) }", "func(f (Nat -> Nat) -> Nat) { f(func(x Nat) { x }) }", "((Nat -> Nat) -> Nat) -> Nat"},
		{"func() { Nat.Zero }", "Nat.Zero", "Nat"},
		// Parameter types inferred (M5).
		{"forall(n) n + 0 == n", "func(n Nat) n + 0 == n", "Prop"},
		{"func(x) { Nat.Succ(x) }", "func(x Nat) { Nat.Succ(x) }", "Nat -> Nat"},
		{"func(x, y) { Nat.Add(y, x) }(1)", "func(y Nat) { y + 1 }", "Nat -> Nat"},
		{"forall(xs) List.Cons(1, xs) == xs", "func(xs List[Nat]) List.Cons(1, xs) == xs", "Prop"},
	}
	for _, tt := range tests {
		term, ty, diags := elabString(t, tt.src, "u")
		if len(diags) > 0 {
			t.Errorf("%s: %s", tt.src, diags[0])
			continue
		}
		if term != tt.term || ty != tt.ty {
			t.Errorf("%s:\ngot  %s : %s\nwant %s : %s", tt.src, term, ty, tt.term, tt.ty)
		}
	}
}

func TestElabErrors(t *testing.T) {
	tests := []struct{ src, msg string }{
		{"x", "1:1: undefined: x"},
		{"Nat.Foo", "1:5: undefined: Nat.Foo"},
		{"Sort(v)", "1:6: undefined level: v"},
		{"Nat.Succ(Prop)", "1:10: type mismatch; expected Nat; found    Type"},
		{"Nat.Succ(Nat.Zero, Nat.Zero)", "1:20: too many arguments: Nat.Succ(Nat.Zero) is not a function"},
		{"Eq.Refl", "1:1: cannot infer the implicit argument A of Eq.Refl"},
		{"Eq.Refl[Nat]", "1:1: cannot infer the implicit argument x of Eq.Refl"},
		{"Eq.Refl[A: Nat, y: Nat.Zero]", "1:17: no implicit parameter y"},
		{"List.Nil[Nat, Nat]", "1:15: too many bracket arguments"},
		{"List", "1:1: cannot infer the implicit argument A of List"},
		{"Nat(Prop)", "1:5: cannot convert Prop to Nat; found Type"},
		{"Nat(Nat.Zero, Nat.Zero)", "1:4: a conversion takes one argument"},
		{"Nat.Zero -> Nat", "1:1: Nat.Zero is not a type"},
		{"forall(x) Nat", "1:8: cannot infer the type of x"},
		{"func[u Level]() Nat", "1:6: level parameters may only be declared in declarations"},
		{"_", "1:1: cannot infer the type of the hole"},
		{"func(x) { x }", "1:6: cannot infer the type of x"},
		{"func(A) Nat", "1:6: undefined: A"},
		// Types that print alike are shown with their implicit arguments.
		{"func(f func(List.Nil[Nat] == List.Nil[Nat]) Nat, h List.Nil[Bool] == List.Nil[Bool]) { f(h) }",
			"1:90: type mismatch; expected Eq[List[Nat]](List.Nil[Nat], List.Nil[Nat]); found    Eq[List[Bool]](List.Nil[Bool], List.Nil[Bool])"},
		{"sorry", "1:1: cannot infer the type of sorry"},
		{"List.Nil[Nat](Nat.Zero)", "1:15: too many arguments: List.Nil is not a function"},
		{"List.Nil[u: 0, u: 1]", "1:16: level u given twice"},
		{"List.Nil[u: x]", "1:13: undefined level: x"},
		{"List.Nil[u: Prop]", "1:13: not a universe level"},
	}
	for _, tt := range tests {
		_, _, diags := elabString(t, tt.src)
		if len(diags) != 1 || !strings.HasPrefix(diags[0], tt.msg) {
			t.Errorf("%s: got %q, want %q", tt.src, diags, tt.msg)
		}
	}
}

// newTestElab returns an elaborator for terms in package p.
func newTestElab(fset *syntax.FileSet, env *kernel.Env, diags *diag.List, lparams ...string) *elab {
	conf := &Config{Path: "p", Universe: testUniverse(env)}
	c := &checker{fset: fset, env: env, conf: conf, diags: diags, universe: conf.Universe.Scope}
	c.pkg = &Package{Name: "p", Path: "p", Scope: map[string]*Object{}}
	c.printer = Printer{Env: env, Pkg: "p"}
	return c.newElab(lparams)
}
