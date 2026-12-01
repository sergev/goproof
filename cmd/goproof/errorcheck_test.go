package main

import (
	"fmt"
	"io"
	"path/filepath"
	"regexp"
	"testing"

	"goproof/diag"
	"goproof/syntax"
)

// The files of examples/errors whose rules are implemented so far. Add a
// file here once the milestone that checks it is done (see its README).
var errorFiles = []string{
	"elim.gp",
	"implicit.gp",
	"inductive.gp",
	"lexical.gp",
	"lookalike.gp",
	"names.gp",
	"sorry.gp",
	"switch.gp",
	"tactics.gp",
	"syntax.gp",
	"termination.gp",
	"types.gp",
	"universe.gp",
}

var marker = regexp.MustCompile(`// (ERROR|WARNING) "(.*)"`)

// TestErrorCheck runs the checker on each file of errorFiles, and matches
// its diagnostics against the ERROR and WARNING comments, line by line:
// each marked line must have a matching diagnostic of that severity, and
// no other line may have one (examples/errors/README.md).
func TestErrorCheck(t *testing.T) {
	for _, name := range errorFiles {
		errorCheck(t, filepath.Join("../../examples/errors", name))
	}
}

type expectation struct {
	severity diag.Severity
	re       *regexp.Regexp
}

func errorCheck(t *testing.T, path string) {
	fset := syntax.NewFileSet()
	list := diag.NewList(fset)
	checkPackage(fset, "", []string{path}, io.Discard, list)
	diags := list.Diagnostics()
	if len(diags) == 0 {
		t.Errorf("%s: no diagnostics", path)
		return
	}
	f := fset.File(diags[0].Pos)
	if f == nil {
		t.Fatalf("%s: %s", path, diags[0].Msg)
	}
	want := map[int]expectation{}
	for n := 1; n <= f.LineCount(); n++ {
		if m := marker.FindSubmatch(f.Line(n)); m != nil {
			sev := diag.Error
			if string(m[1]) == "WARNING" {
				sev = diag.Warning
			}
			want[n] = expectation{sev, regexp.MustCompile(string(m[2]))}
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
