package elab

import (
	"strings"
	"testing"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

// TestRewriteIff rewrites with an equivalence in a package that declares
// Propext as std/logic does (§7.4).
func TestRewriteIff(t *testing.T) {
	src := `package logic

axiom Propext[a, b Prop](h a <-> b) a == b

var [P, Q Prop]

theorem R(h P <-> Q, hq Q) P {
	rewrite h
	exact hq
}

theorem S(h P <-> Q, hp P) Q {
	rewrite <-h
	exact hp
}

theorem T(h P <-> Q, hp P) Q {
	rewrite h at hp
	exact hp
}

#axioms R
`
	fset := syntax.NewFileSet()
	f, errs := syntax.ParseFile(fset, "logic.gp", []byte(src))
	if len(errs) > 0 {
		t.Fatal(errs[0].Msg)
	}
	env := kernel.NewEnv()
	prelude, err := LoadPrelude(fset, env)
	if err != nil {
		t.Fatal(err)
	}
	var out strings.Builder
	diags := diag.NewList(fset)
	Check(fset, []*syntax.SourceFile{f}, env, &Config{Path: "std/logic", Universe: prelude, Out: &out}, diags)
	for _, d := range diags.Diagnostics() {
		t.Errorf("%s: %s", fset.Position(d.Pos), d.Msg)
	}
	if !strings.Contains(out.String(), "R depends on axioms: Propext") {
		t.Errorf("got %q", out.String())
	}
}
