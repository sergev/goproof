package elab

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"testing"

	"goproof/diag"
	"goproof/syntax"
)

// checkSource parses and checks the files of one package.
func checkSource(t *testing.T, fset *syntax.FileSet, paths ...string) *diag.List {
	t.Helper()
	diags := diag.NewList(fset)
	var files []*syntax.SourceFile
	for _, path := range paths {
		src, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		f, errs := syntax.ParseFile(fset, path, src)
		diags.AddSyntax(errs)
		files = append(files, f)
	}
	if diags.ErrorCount() == 0 {
		env := testEnv(t)
		Check(fset, files, env, &Config{Universe: testUniverse(env)}, diags)
	}
	return diags
}

var marker = regexp.MustCompile(`// (ERROR|WARNING) "(.*)"`)

// TestCheck checks each file of testdata as a package of its own. Files
// that start with "// errorcheck" must report diagnostics matching their
// ERROR and WARNING comments, line by line, as in examples/errors; other
// files must check with no diagnostics.
func TestCheck(t *testing.T) {
	paths, _ := filepath.Glob("testdata/*.gp")
	for _, path := range paths {
		src, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		fset := syntax.NewFileSet()
		diags := checkSource(t, fset, path).Diagnostics()
		if !bytes.HasPrefix(src, []byte("// errorcheck\n")) {
			for _, d := range diags {
				p := fset.Position(d.Pos)
				t.Errorf("%s:%d:%d: %s: %s", path, p.Line, p.Column, d.Severity, d.Msg)
			}
			continue
		}
		errorCheck(t, fset, path, src, diags)
	}
}

type expectation struct {
	severity diag.Severity
	re       *regexp.Regexp
}

func errorCheck(t *testing.T, fset *syntax.FileSet, path string, src []byte, diags []*diag.Diagnostic) {
	want := map[int]expectation{}
	for n, line := range bytes.Split(src, []byte("\n")) {
		if m := marker.FindSubmatch(line); m != nil {
			sev := diag.Error
			if string(m[1]) == "WARNING" {
				sev = diag.Warning
			}
			want[n+1] = expectation{sev, regexp.MustCompile(string(m[2]))}
		}
	}
	got := map[int][]*diag.Diagnostic{}
	for _, d := range diags {
		line := fset.Position(d.Pos).Line
		got[line] = append(got[line], d)
	}
	for line, w := range want {
		found := false
		for _, d := range got[line] {
			found = found || d.Severity == w.severity && w.re.MatchString(d.Msg)
		}
		if !found {
			t.Errorf("%s:%d: no %s matching %q; got %s", path, line, w.severity, w.re, describe(got[line]))
		}
	}
	for line, ds := range got {
		if _, ok := want[line]; !ok || len(ds) > 1 {
			t.Errorf("%s:%d: unexpected %s", path, line, describe(ds))
		}
	}
}

func describe(ds []*diag.Diagnostic) string {
	if len(ds) == 0 {
		return "nothing"
	}
	s := ""
	for i, d := range ds {
		if i > 0 {
			s += ", "
		}
		s += fmt.Sprintf("%s %q", d.Severity, d.Msg)
	}
	return s
}

func TestPackageClause(t *testing.T) {
	dir := t.TempDir()
	a, b := filepath.Join(dir, "a.gp"), filepath.Join(dir, "b.gp")
	os.WriteFile(a, []byte("package p\n\naxiom A() Prop\n"), 0o644)
	os.WriteFile(b, []byte("package q\n\naxiom A() Prop\n"), 0o644)
	fset := syntax.NewFileSet()
	ds := checkSource(t, fset, a, b).Diagnostics()
	if len(ds) != 1 || ds[0].Msg != "package q; expected package p" {
		t.Errorf("got %s", describe(ds))
	}
}
