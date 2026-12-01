package elab

import (
	"strings"
	"testing"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

// checkString checks one source file, with the prelude.
func checkString(t *testing.T, src string) []*diag.Diagnostic {
	t.Helper()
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
	diags := diag.NewList(fset)
	Check(fset, []*syntax.SourceFile{f}, env, &Config{Universe: prelude}, diags)
	return diags.Diagnostics()
}

func TestNestedOccurrences(t *testing.T) {
	var got []string
	nestedHook = func(e *elab, occs []*occurrence) {
		var s []string
		for _, o := range occs {
			s = append(s, e.str(o.term()))
		}
		got = append(got, strings.Join(s, "; "))
	}
	defer func() { nestedHook = nil }()
	for _, tc := range []struct{ src, want string }{
		{"type Tree[A Type] inductive { Node(label A, children List[Tree[A]]) }", "List[Tree"},
		{"type T inductive { Leaf; Pair(p Prod[Nat, T]) }", "Prod[Nat, T]"},
		{"type T inductive { Mk(xs List[List[T]], ys List[T]) }", "List[List[T]]; List[T]"},
		{"type T inductive { Mk(f func(Nat) List[T]) }", "List[T]"},
		{"type T inductive { Mk(n Nat) }\ntype U inductive { Mk(xs List[U], t T) }", "List[U]"},
		{"type T inductive { Mk(o Prod[T, U], u U) }\ntype U inductive { Mk(xs List[T]) }", "Prod[T, U]; List[T]"},
	} {
		got = nil
		checkString(t, "package p\n\n"+tc.src+"\n")
		if !strings.Contains(strings.Join(got, "|"), tc.want) {
			t.Errorf("%s: got %q, want %q", tc.src, got, tc.want)
		}
	}
}

func TestNestedErrors(t *testing.T) {
	for _, tc := range []struct{ src, want string }{
		{"type T inductive { Mk(w W[Nat](T)) }\ntype W[A Type] inductive(B Type) { Mk : W[A](Nat) }",
			"the group's types are in an index of W"},
		{"type T inductive { Mk(n Nat, v Vec[T](n)) }\ntype Vec[A Type] inductive(n Nat) { Nil : Vec[A](0) }", ""},
		{"type T inductive { Mk(f func(B Type) List[Prod[B, T]]) }", "mentions a bound variable"},
		{"type T inductive { Mk(h Exists[T, func(t T) { True }]) }", "Exists eliminates only into Prop"},
		{"type T inductive(B Type) { Mk : T(List[T(Nat)]) }", "in an index of T"},
	} {
		ds := checkString(t, "package p\n\n"+tc.src+"\n")
		var msgs []string
		for _, d := range ds {
			msgs = append(msgs, d.Msg)
		}
		all := strings.Join(msgs, "\n")
		if tc.want == "" && strings.Contains(all, "is not supported:") || !strings.Contains(all, tc.want) {
			t.Errorf("%s: got %q, want %q", tc.src, all, tc.want)
		}
	}
}
