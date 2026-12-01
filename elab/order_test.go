package elab

import (
	"strings"
	"testing"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

func TestOrder(t *testing.T) {
	src := `package p
func a() Nat { b(c) }
func b(n Nat) Nat { n }
type T inductive { Mk(u U) }
func c() Nat { 0 }
type U inductive { Mk(t T) }
func d(x T) Nat { 0 }
axiom e() Prop
`
	fset := syntax.NewFileSet()
	f, errs := syntax.ParseFile(fset, "x.gp", []byte(src))
	if len(errs) > 0 {
		t.Fatal(errs[0].Msg)
	}
	c := &checker{fset: fset, files: []*syntax.SourceFile{f}, env: kernel.NewEnv(), conf: &Config{}, diags: diag.NewList(fset)}
	c.pkg = &Package{Scope: map[string]*Object{}}
	c.packageClause()
	c.collect()
	var got []string
	for _, g := range c.order() {
		var names []string
		for _, d := range g.decls {
			names = append(names, d.obj.Name)
		}
		s := strings.Join(names, ",")
		if g.recursive {
			s += "*"
		}
		got = append(got, s)
	}
	want := "b c a T,U* d e"
	if s := strings.Join(got, " "); s != want {
		t.Errorf("order: got %s, want %s", s, want)
	}
}
