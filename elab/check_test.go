package elab

import (
	"bytes"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

var update = flag.Bool("update", false, "update golden files")

// checkSource parses and checks the files of one package. The output of
// directives goes to out.
func checkSource(t *testing.T, fset *syntax.FileSet, out io.Writer, paths ...string) *diag.List {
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
		_, env, prelude := sharedPrelude(t)
		Check(fset, files, env, &Config{Universe: prelude, Out: out}, diags)
	}
	return diags
}

var marker = regexp.MustCompile(`// (ERROR|WARNING|NOTE) "(.*)"`)

// TestCheck checks each file of testdata as a package of its own. Files
// that start with "// errorcheck" must report diagnostics matching their
// ERROR and WARNING comments, line by line, as in examples/testdata/errors; other
// files must check with no diagnostics.
func TestCheck(t *testing.T) {
	paths, _ := filepath.Glob("testdata/*.gp")
	for _, path := range paths {
		src, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		fset, _, _ := sharedPrelude(t)
		var out bytes.Buffer
		diags := checkSource(t, fset, &out, path).Diagnostics()
		golden := strings.TrimSuffix(path, ".gp") + ".out"
		if *update && out.Len() > 0 {
			if err := os.WriteFile(golden, out.Bytes(), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		if want, err := os.ReadFile(golden); err == nil || out.Len() > 0 {
			if !bytes.Equal(out.Bytes(), want) {
				t.Errorf("%s: output differs from %s; run go test -update and inspect the diff:\n%s", path, golden, out.Bytes())
			}
		}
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
			switch string(m[1]) {
			case "WARNING":
				sev = diag.Warning
			case "NOTE":
				sev = diag.Note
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
	ds := checkSource(t, fset, nil, a, b).Diagnostics()
	if len(ds) != 1 || ds[0].Msg != "package q; expected package p" {
		t.Errorf("got %s", describe(ds))
	}
}

func TestInductiveTypes(t *testing.T) {
	fset := syntax.NewFileSet()
	src := []byte(`package p
type Color inductive { Red; Green }
type List[A Type] inductive { Nil; Cons(head A, tail List[A]) }
type Box[u Level, A Sort(u)] inductive { Mk(x A) }
type Wrap inductive { Mk(t Type) }
type Ord inductive { Zero; Lim(f func(Nat) Ord) }
type Vec[A Type] inductive(n Nat) {
	Nil: Vec[A](Nat.Zero)
	Cons(x A, xs Vec[A](n)): Vec[A](Nat.Succ(n))
}
type Sigma[u, v Level, A Sort(u), B func(A) Sort(v)] struct { fst A; snd B(fst) }
`)
	f, errs := syntax.ParseFile(fset, "x.gp", src)
	if len(errs) > 0 {
		t.Fatal(errs[0].Msg)
	}
	env := testEnv(t)
	diags := diag.NewList(fset)
	Check(fset, []*syntax.SourceFile{f}, env, &Config{Universe: testUniverse(env)}, diags)
	for _, d := range diags.Diagnostics() {
		t.Fatal(d.Msg)
	}
	p := &Printer{Env: env, Pkg: "p", Explicit: true}
	for name, want := range map[string]string{
		"Color":     "Type",
		"List":      "func[A Type]() Type",
		"List.Cons": "func[A Type]() A -> List[A] -> List[A]",
		"Box":       "func[A Sort(u)]() Sort(max(1, u))",
		"Wrap":      "Type(1)",
		"Ord.Lim":   "(Nat -> Ord) -> Ord",
		"Vec":       "func[A Type]() Nat -> Type",
		"Vec.Cons":  "func[A Type, n Nat]() A -> Vec[A](n) -> Vec[A](Nat.Succ(n))",
		"Sigma":     "func[A Sort(u), B A -> Sort(v)]() Sort(max(1, max(u, v)))",
		"Sigma.Mk":  "func[A Sort(u), B A -> Sort(v)](fst A) B(fst) -> Sigma[A, B]",
		"Color.Rec": "func[motive Color -> Sort(u)]() motive(Color.Red) -> motive(Color.Green) -> (func(t Color) motive(t))",
	} {
		parts := strings.Split(name, ".")
		d, ok := env.Lookup(kernel.MkName("p", parts...))
		if !ok {
			t.Errorf("%s not declared", name)
			continue
		}
		if got := p.String(d.Type()); got != want {
			t.Errorf("%s: got %s, want %s", name, got, want)
		}
	}
}

// TestTacticErrorGoals checks that every error inside a tactic block of
// the error files of testdata shows the goals (Appendix B), but for "no
// goals" and termination.
func TestTacticErrorGoals(t *testing.T) {
	paths, _ := filepath.Glob("testdata/*_errors.gp")
	for _, path := range paths {
		fset, _, _ := sharedPrelude(t)
		diags := checkSource(t, fset, io.Discard, path)
		src, _ := os.ReadFile(path)
		fset2 := syntax.NewFileSet()
		f, _ := syntax.ParseFile(fset2, path, src)
		var blocks [][2]int // byte offsets
		syntax.Inspect(f, func(n syntax.Node) bool {
			if b, ok := n.(*syntax.TacticBlock); ok {
				blocks = append(blocks, [2]int{fset2.Position(b.Pos()).Offset, fset2.Position(b.End()).Offset})
			}
			return true
		})
		inBlock := func(p syntax.Position) bool {
			for _, b := range blocks {
				if p.Offset >= b[0] && p.Offset < b[1] {
					return true
				}
			}
			return false
		}
		for _, d := range diags.Diagnostics() {
			p := fset.Position(d.Pos)
			// Termination is checked after elaboration, not by a tactic.
			if d.Severity != diag.Error || d.Msg == "no goals" || strings.HasPrefix(d.Msg, "cannot prove termination") || !inBlock(p) {
				continue
			}
			if !slices.ContainsFunc(d.Notes, func(n *diag.Diagnostic) bool { return strings.HasPrefix(n.Msg, "|- ") }) {
				t.Errorf("%s:%d:%d: %s: no goals shown", path, p.Line, p.Column, d.Msg)
			}
		}
	}
}
