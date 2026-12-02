package main

import (
	"fmt"
	"goproof/limit"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"runtime/debug"
	"strings"
	"testing"
	"time"

	"goproof/diag"
	"goproof/syntax"
)

// The files of examples/testdata/errors whose rules are implemented so far. Add a
// file here once the milestone that checks it is done (see its README).
var errorFiles = []string{
	"automation.gp",
	"derive.gp",
	"elim.gp",
	"implicit.gp",
	"inductive.gp",
	"instances.gp",
	"lexical.gp",
	"listlit.gp",
	"lookalike.gp",
	"memory.gp",
	"memory_eval.gp",
	"names.gp",
	"sorry.gp",
	"switch.gp",
	"modules.gp",
	"tactics.gp",
	"syntax.gp",
	"termination.gp",
	"timeout.gp",
	"types.gp",
	"universe.gp",
}

// The packages of examples/testdata/errors/multi to check, each with the tree
// whose ERROR comments its diagnostics must match.
var errorDirs = []struct{ dir, tree string }{
	{"multi/unexported", "multi/unexported"},
	{"multi/ambiguous", "multi/ambiguous"},
	{"multi/cycle/a", "multi/cycle"},
}

var marker = regexp.MustCompile(`// (ERROR|WARNING|NOTE) "(.*)"`)

// TestErrorCheck runs the checker on each file of errorFiles, and on each
// package of errorDirs, and matches its diagnostics against the ERROR and
// WARNING comments, line by line: each marked line must have a matching
// diagnostic of that severity, and no other line may have one
// (examples/testdata/errors/README.md).
func TestErrorCheck(t *testing.T) {
	root := "../../examples/testdata/errors"
	for _, name := range errorFiles {
		path := filepath.Join(root, name)
		errorCheck(t, path, []string{path})
	}
	for _, d := range errorDirs {
		var files []string
		filepath.WalkDir(filepath.Join(root, d.tree), func(p string, _ os.DirEntry, _ error) error {
			if strings.HasSuffix(p, ".gp") {
				files = append(files, p)
			}
			return nil
		})
		errorCheck(t, filepath.Join(root, d.dir), files)
	}
}

type expectation struct {
	severity diag.Severity
	re       *regexp.Regexp
}

type fileLine struct {
	file string
	line int
}

// errorCheck checks path, and matches its diagnostics against the marks
// of files.
func errorCheck(t *testing.T, path string, files []string) {
	fset := syntax.NewFileSet()
	list := diag.NewList(fset)
	var guard *limit.Guard
	maxMem, timeout := errorcheckFlags(t, files[0])
	if maxMem > 0 {
		// The heap left by other tests is not this check's.
		runtime.GC()
		defer debug.SetMemoryLimit(debug.SetMemoryLimit(int64(maxMem)))
		guard = limit.New(int64(maxMem))
	}
	if timeout > 0 {
		if guard == nil {
			guard = limit.New(0)
		}
		guard.Timeout = timeout
	}
	if err := checkPaths(fset, []string{path}, checkOptions{guard: guard}, io.Discard, list); err != nil {
		t.Fatalf("%s: %v", path, err)
	}
	abs := func(p string) string {
		a, _ := filepath.Abs(p)
		return a
	}
	want := map[fileLine]expectation{}
	for _, name := range files {
		src, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		for n, line := range strings.Split(string(src), "\n") {
			if m := marker.FindStringSubmatch(line); m != nil {
				sev := diag.Error
				switch m[1] {
				case "WARNING":
					sev = diag.Warning
				case "NOTE":
					sev = diag.Note
				}
				want[fileLine{abs(name), n + 1}] = expectation{sev, regexp.MustCompile(m[2])}
			}
		}
	}
	got := map[fileLine][]*diag.Diagnostic{}
	for _, d := range list.Diagnostics() {
		p := fset.Position(d.Pos)
		k := fileLine{abs(p.Filename), p.Line}
		got[k] = append(got[k], d)
	}
	if len(got) == 0 {
		t.Errorf("%s: no diagnostics", path)
	}
	for k, w := range want {
		found := false
		for _, d := range got[k] {
			found = found || d.Severity == w.severity && w.re.MatchString(d.Msg)
		}
		if !found {
			t.Errorf("%s:%d: no %s matching %q; got %s", k.file, k.line, w.severity, w.re, describe(got[k]))
		}
	}
	for k, ds := range got {
		if _, ok := want[k]; !ok || len(ds) > 1 {
			t.Errorf("%s:%d: unexpected %s", k.file, k.line, describe(ds))
		}
	}
}

// errorcheckFlags returns the options of the first line of file,
// "// errorcheck -maxmem=size -timeout=duration", or zeros.
func errorcheckFlags(t *testing.T, file string) (memSize, time.Duration) {
	src, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	first, _, _ := strings.Cut(string(src), "\n")
	opts, ok := strings.CutPrefix(first, "// errorcheck")
	var maxMem memSize
	var timeout time.Duration
	if !ok {
		return 0, 0
	}
	for _, f := range strings.Fields(opts) {
		if v, ok := strings.CutPrefix(f, "-maxmem="); ok {
			if err := maxMem.Set(v); err != nil {
				t.Fatalf("%s: %v", file, err)
			}
		} else if v, ok := strings.CutPrefix(f, "-timeout="); ok {
			if timeout, err = time.ParseDuration(v); err != nil {
				t.Fatalf("%s: %v", file, err)
			}
		} else {
			t.Fatalf("%s: unknown errorcheck option %s", file, f)
		}
	}
	return maxMem, timeout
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
