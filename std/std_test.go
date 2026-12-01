package std_test

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/elab"
	"goproof/kernel"
	"goproof/syntax"
)

// allowed lists the axioms that each package may depend on (spec §8.7).
var allowed = map[string][]string{
	"std/logic":     {"Propext"},
	"std/classical": {"Choice"},
}

// TestPackages checks each package of the standard library on its own,
// against the prelude: with no errors, no sorry, and no axioms but those
// it allows.
func TestPackages(t *testing.T) {
	dirs, _ := filepath.Glob("*")
	for _, dir := range dirs {
		if info, err := os.Stat(dir); err != nil || !info.IsDir() || dir == "prelude" {
			continue
		}
		t.Run(dir, func(t *testing.T) { checkStd(t, dir) })
	}
}

func checkStd(t *testing.T, dir string) {
	path := "std/" + dir
	names, _ := filepath.Glob(filepath.Join(dir, "*.gp"))
	fset := syntax.NewFileSet()
	diags := diag.NewList(fset)
	var files []*syntax.SourceFile
	for _, name := range names {
		src, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		f, errs := syntax.ParseFile(fset, name, src)
		diags.AddSyntax(errs)
		files = append(files, f)
	}
	env := kernel.NewEnv()
	prelude, err := elab.LoadPrelude(fset, env)
	if err != nil {
		t.Fatal(err)
	}
	var pkg *elab.Package
	if diags.ErrorCount() == 0 {
		pkg = elab.Check(fset, files, env, &elab.Config{Path: path, Universe: prelude}, diags)
	}
	for _, d := range diags.Diagnostics() {
		if d.Severity == diag.Error || strings.Contains(d.Msg, "sorry") {
			t.Errorf("%s: %s", fset.Position(d.Pos), d.Msg)
		}
	}
	if pkg == nil {
		return
	}
	for _, n := range declarations(pkg) {
		for _, a := range elab.Axioms(env, n) {
			if !slices.Contains(allowed[path], a.Last()) {
				t.Errorf("%s depends on the axiom %s", n, a)
			}
		}
	}
}

// declarations returns the kernel names of the declarations of pkg: its
// objects, their members, and its methods.
func declarations(pkg *elab.Package) []kernel.Name {
	var out []kernel.Name
	var add func(o *elab.Object)
	add = func(o *elab.Object) {
		out = append(out, o.KName)
		for _, m := range o.Members {
			if m.KName != o.KName {
				add(m)
			}
		}
	}
	for _, o := range pkg.Scope {
		add(o)
	}
	for _, ms := range pkg.Methods {
		for _, m := range ms {
			add(m)
		}
	}
	return out
}
