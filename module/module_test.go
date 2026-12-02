package module

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/syntax"
)

func TestParseModFile(t *testing.T) {
	for src, want := range map[string]string{
		"module example.com/m\n":    "example.com/m",
		"// c\n\nmodule a/b // x\n": "a/b",
		"module \"q\"\n":            "q",
		"":                          "",
		"module std/x\n":            "",
		"module a\nmodule b\n":      "",
		"require x\n":               "",
		"module /abs\n":             "",
	} {
		got, err := ParseModFile([]byte(src))
		if got != want || (want == "") != (err != nil) {
			t.Errorf("ParseModFile(%q) = %q, %v; want %q", src, got, err, want)
		}
	}
}

func loader(t *testing.T) (*Loader, *diag.List) {
	t.Helper()
	m, err := FindModule("testdata/m/a")
	if err != nil || m == nil {
		t.Fatal(m, err)
	}
	fset := syntax.NewFileSet()
	diags := diag.NewList(fset)
	return &Loader{Fset: fset, Diags: diags, Module: m, Std: os.DirFS("../std")}, diags
}

func TestLoadOrder(t *testing.T) {
	l, diags := loader(t)
	if l.Module.Path != "example.com/m" || filepath.Base(l.Module.Root) != "m" {
		t.Fatalf("module %+v", l.Module)
	}
	p := l.LoadDir("testdata/m/a")
	for _, d := range diags.Diagnostics() {
		t.Error(d.Msg)
	}
	if p == nil || p.Path != "example.com/m/a" {
		t.Fatalf("got %+v", p)
	}
	var paths []string
	for _, q := range l.Order() {
		paths = append(paths, q.Path)
	}
	if got := strings.Join(paths, " "); got != "example.com/m/c example.com/m/b std/eq example.com/m/a" {
		t.Errorf("order %s", got)
	}
	if q := l.Package("std/eq"); q == nil || len(q.Files) == 0 || q.Files[0].Filename != "std/eq/eq.gp" {
		t.Errorf("std/eq: %+v", q)
	}
}

func TestLoadErrors(t *testing.T) {
	l, diags := loader(t)
	l.LoadDir("testdata/m/x")
	l.LoadDir("testdata/m/bad")
	var msgs []string
	for _, d := range diags.Diagnostics() {
		msgs = append(msgs, d.Msg)
	}
	all := strings.Join(msgs, "\n")
	for _, want := range []string{
		"import cycle: example.com/m/x imports example.com/m/y imports example.com/m/x",
		`cannot find package "example.com/m/none"`,
		`cannot find package "other.org/z": it is not in the standard library or in module example.com/m`,
		`cannot find package "std/none" in the standard library`,
		"cannot import std/prelude",
	} {
		if !strings.Contains(all, want) {
			t.Errorf("missing %q in:\n%s", want, all)
		}
	}
}

func TestImportPath(t *testing.T) {
	l, _ := loader(t)
	if got := l.ImportPath("testdata/m"); got != "example.com/m" {
		t.Errorf("root: %q", got)
	}
	if got := l.ImportPath("testdata/m/b"); got != "example.com/m/b" {
		t.Errorf("b: %q", got)
	}
	l.Module = nil
	if got := l.ImportPath("../std/nat"); got != "std/nat" {
		t.Errorf("std: %q", got)
	}
	if got := l.ImportPath("."); got != "" {
		t.Errorf("elsewhere: %q", got)
	}
}

func TestOutsideModule(t *testing.T) {
	fset := syntax.NewFileSet()
	diags := diag.NewList(fset)
	l := &Loader{Fset: fset, Diags: diags, Std: os.DirFS("../std")}
	l.LoadDir("testdata/m/b")
	if ds := diags.Diagnostics(); len(ds) != 1 || !strings.Contains(ds[0].Msg, "outside a module") {
		t.Errorf("got %v", ds)
	}
}

func TestOverlay(t *testing.T) {
	l, diags := loader(t)
	abs := func(p string) string {
		a, err := filepath.Abs(p)
		if err != nil {
			t.Fatal(err)
		}
		return a
	}
	stdDir := abs("../std")
	l.StdDir = stdDir
	l.Overlay = map[string][]byte{
		// An open document replaces a.gp: it imports c, not b.
		abs("testdata/m/a/a.gp"): []byte("package a\n\nimport (\n\t\"example.com/m/c\"\n\t\"std/eq\"\n)\n"),
		// A new document, not on disk, joins the package c.
		abs("testdata/m/c/new.gp"): []byte("package c\n\nfunc New() Nat { 1 }\n"),
		// A document of the standard library on disk.
		filepath.Join(stdDir, "eq", "eq.gp"): []byte("package eq\n"),
	}
	p := l.LoadDir("testdata/m/a")
	for _, d := range diags.Diagnostics() {
		t.Error(d.Msg)
	}
	var paths []string
	for _, q := range l.Order() {
		paths = append(paths, q.Path)
	}
	if got := strings.Join(paths, " "); got != "example.com/m/c std/eq example.com/m/a" || p == nil {
		t.Errorf("order with an overlay: %s", got)
	}
	c := l.Package("example.com/m/c")
	if c == nil || len(c.Files) != 2 || filepath.Base(c.Files[1].Filename) != "new.gp" {
		t.Errorf("package c with a new document: %+v", c)
	}
	eq := l.Package("std/eq")
	if eq == nil || len(eq.Files) != 1 || len(eq.Files[0].Decls) != 0 || eq.Files[0].Filename != "std/eq/eq.gp" {
		t.Errorf("std/eq with an overlay: %+v", eq)
	}
}
