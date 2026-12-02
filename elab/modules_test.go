package elab

import (
	"bytes"
	"os"
	"path/filepath"
	"testing"

	"goproof/diag"
	"goproof/kernel"
	"goproof/module"
	"goproof/syntax"
)

// checkModuleDir checks the package in dir and those it imports, through
// the loader, in one environment. Only dir's package writes to out.
func checkModuleDir(t *testing.T, dir string, out *bytes.Buffer) (*syntax.FileSet, []*diag.Diagnostic) {
	fset, diags, _ := checkModule(t, dir, out)
	return fset, diags
}

// checkModule is checkModuleDir, which also returns the checked packages,
// by path.
func checkModule(t *testing.T, dir string, out *bytes.Buffer) (*syntax.FileSet, []*diag.Diagnostic, map[string]*Package) {
	t.Helper()
	m, err := module.FindModule(dir)
	if err != nil {
		t.Fatal(err)
	}
	fset := syntax.NewFileSet()
	diags := diag.NewList(fset)
	l := &module.Loader{Fset: fset, Diags: diags, Module: m, Std: os.DirFS("../std")}
	target := l.LoadDir(dir)
	if target == nil || diags.ErrorCount() > 0 {
		return fset, diags.Diagnostics(), nil
	}
	env := kernel.NewEnv()
	prelude, err := LoadPrelude(fset, env)
	if err != nil {
		t.Fatal(err)
	}
	checked := map[string]*Package{}
	for _, p := range l.Order() {
		imports := map[string]*Package{}
		for _, imp := range p.Imports {
			imports[imp.Path] = checked[imp.Path]
		}
		conf := &Config{Path: p.Path, Universe: prelude, Imports: imports}
		if p == target {
			conf.Out = out
		}
		checked[p.Path] = Check(fset, p.Files, env, conf, diags)
	}
	return fset, diags.Diagnostics(), checked
}

// TestModules checks each package of the module testdata/mods/m, with
// its imports, as TestCheck checks single files.
func TestModules(t *testing.T) {
	dirs, _ := filepath.Glob("testdata/mods/m/*")
	for _, dir := range dirs {
		if info, err := os.Stat(dir); err != nil || !info.IsDir() {
			continue
		}
		var out bytes.Buffer
		fset, diags := checkModuleDir(t, dir, &out)
		golden := dir + ".out"
		if *update && out.Len() > 0 {
			if err := os.WriteFile(golden, out.Bytes(), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		if want, err := os.ReadFile(golden); err == nil || out.Len() > 0 {
			if !bytes.Equal(out.Bytes(), want) {
				t.Errorf("%s: output differs from %s:\n%s", dir, golden, out.Bytes())
			}
		}
		names, _ := filepath.Glob(filepath.Join(dir, "*.gp"))
		for _, name := range names {
			src, err := os.ReadFile(name)
			if err != nil {
				t.Fatal(err)
			}
			var mine []*diag.Diagnostic
			for _, d := range diags {
				if fset.Position(d.Pos).Filename == name || d.Pos == syntax.NoPos {
					mine = append(mine, d)
				}
			}
			if !bytes.HasPrefix(src, []byte("// errorcheck\n")) {
				for _, d := range mine {
					p := fset.Position(d.Pos)
					t.Errorf("%s:%d:%d: %s", name, p.Line, p.Column, d.Msg)
				}
				continue
			}
			errorCheck(t, fset, name, src, mine)
		}
	}
}

// TestSimpSets checks that a package sees the @simp theorems of the
// packages it imports, directly or not (§6.10).
func TestSimpSets(t *testing.T) {
	_, diags, checked := checkModule(t, "testdata/mods/m/simpuse", nil)
	if len(diags) > 0 {
		t.Fatalf("diagnostics: %v", diags[0].Msg)
	}
	mid := "example.com/m/simpmid"
	c := &checker{pkg: checked["example.com/m/simpuse"], conf: &Config{Imports: map[string]*Package{mid: checked[mid]}}}
	names := map[string]bool{}
	for _, n := range c.simpSet() {
		names[n.String()] = true
	}
	for _, want := range []string{`"example.com/m/simplib".DoubleZero`, `"example.com/m/simpmid".Twice`, `"example.com/m/simpuse".local`} {
		if !names[want] {
			t.Errorf("missing @simp theorem %s in %v", want, names)
		}
	}
}
