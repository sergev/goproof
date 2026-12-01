package elab

import (
	"bytes"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

func TestIsEquationName(t *testing.T) {
	for s, want := range map[string]bool{
		"Unfold": true, "Eq1": true, "Eq12": true,
		"Eq": false, "Eq0": false, "Eq01": false, "Eqx": false, "Eq-1": false, "unfold": false,
	} {
		if got := isEquationName(s); got != want {
			t.Errorf("isEquationName(%q) = %v", s, got)
		}
	}
}

// reflEquation declares f.Eq1: f(xs) == f(xs), by hand.
func reflEquation(c *checker, objs []*Object) {
	for _, obj := range objs {
		if obj.Kind != ObjFunc || c.pkg.Path != "p" {
			continue
		}
		d, _ := c.env.Lookup(obj.KName)
		var ls []*kernel.Level
		for _, p := range d.LevelParams() {
			ls = append(ls, kernel.LParam(p))
		}
		var xs []*kernel.Expr
		ty := d.Type()
		for ty.Kind() == kernel.KPi {
			x := kernel.NewLocal(ty.Name(), ty.Info(), ty.Type())
			xs = append(xs, x)
			ty = kernel.Instantiate(ty.Body(), x)
		}
		tc := c.env.NewTypeChecker(d.LevelParams())
		s, err := tc.WHNF(must(tc.Infer(ty)))
		if err != nil {
			panic(err)
		}
		app := kernel.App(kernel.Const(obj.KName, ls...), xs...)
		eq := kernel.App(prelude("Eq", s.SortLevel()), ty, app, app)
		refl := kernel.App(prelude("Eq.Refl", s.SortLevel()), ty, app)
		if err := c.addEquation(obj, "Eq1", d.LevelParams(), kernel.PiOver(xs, eq), kernel.LamOver(xs, refl)); err != nil {
			panic(err)
		}
	}
}

func must(t *kernel.Expr, err error) *kernel.Expr {
	if err != nil {
		panic(err)
	}
	return t
}

// TestEquationNames resolves equations declared by hand.
func TestEquationNames(t *testing.T) {
	equationHook = reflEquation
	defer func() { equationHook = nil }()
	src := `package p

func double(n Nat) Nat { n + n }

func (n Nat) Triple() Nat { n + n + n }

theorem DoubleTwo() double(2) == double(2) { exact double.Eq1(2) }

theorem TripleTwo() Nat.Triple(2) == Nat.Triple(2) { exact Nat.Triple.Eq1(2) }

#check double.Eq1
#check Nat.Triple.Eq1
#print double.Eq1
#axioms double.Eq1

theorem Missing() double(2) == double(2) { exact double.Eq2(2) }

theorem MissingUnfold() double(2) == double(2) { exact Nat.Triple.Unfold(2) }

theorem NotFunc() True { exact DoubleTwo.Eq1 }

func Local(double Nat) Nat { double.Eq1 }
`
	fset := syntax.NewFileSet()
	f, errs := syntax.ParseFile(fset, "x.gp", []byte(src))
	if len(errs) > 0 {
		t.Fatal(errs[0].Msg)
	}
	env := kernel.NewEnv()
	prelude, err := LoadPrelude(fset, env)
	if err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	diags := diag.NewList(fset)
	Check(fset, []*syntax.SourceFile{f}, env, &Config{Universe: prelude, Out: &out}, diags)
	want := []string{
		"undefined: double.Eq2",
		"undefined: Nat.Triple.Unfold",
		"undefined: DoubleTwo.Eq1",
		"Nat has no field or method Eq1",
	}
	ds := diags.Diagnostics()
	if len(ds) != len(want) {
		t.Fatalf("got %s", describe(ds))
	}
	for i, d := range ds {
		if d.Msg != want[i] {
			t.Errorf("got %q, want %q", d.Msg, want[i])
		}
	}
	for _, s := range []string{
		"double.Eq1(n Nat) double(n) == double(n)",
		"Nat.Triple.Eq1(n Nat) Nat.Triple(n) == Nat.Triple(n)",
		"theorem double.Eq1",
		"double.Eq1 depends on no axioms",
	} {
		if !strings.Contains(out.String(), s) {
			t.Errorf("output lacks %q:\n%s", s, out.String())
		}
	}
}
