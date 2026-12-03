package main

import (
	"bytes"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/elab"
	"goproof/export"
	"goproof/kernel"
	"goproof/limit"
	"goproof/module"
	"goproof/std"
	"goproof/syntax"
)

// checkDirs checks the packages in dirs, with the loader l, and returns
// the environment.
func checkDirs(t *testing.T, l *module.Loader, dirs ...string) *kernel.Env {
	t.Helper()
	env := kernel.NewEnv()
	prelude, err := elab.LoadPrelude(l.Fset, env)
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range dirs {
		l.LoadDir(d)
	}
	pkgs := map[string]*elab.Package{}
	for _, p := range l.Order() {
		imports := map[string]*elab.Package{}
		for _, imp := range p.Imports {
			imports[imp.Path] = pkgs[imp.Path]
		}
		pkgs[p.Path] = elab.Check(l.Fset, p.Files, env, &elab.Config{Path: p.Path, Universe: prelude, Imports: imports}, l.Diags)
	}
	if l.Diags.ErrorCount() > 0 {
		var b strings.Builder
		l.Diags.Print(&b, false)
		t.Fatal(b.String())
	}
	return env
}

// checkModule writes files as a module, checks its packages pkgs, and
// returns the environment.
func checkModule(t *testing.T, files map[string]string, pkgs ...string) *kernel.Env {
	t.Helper()
	root := t.TempDir()
	files["goproof.mod"] = "module example.com/x\n"
	for name, src := range files {
		p := filepath.Join(root, name)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	mod, err := module.FindModule(root)
	if err != nil {
		t.Fatal(err)
	}
	fset := syntax.NewFileSet()
	l := &module.Loader{Fset: fset, Diags: diag.NewList(fset), Module: mod, Std: std.FS}
	var dirs []string
	for _, p := range pkgs {
		dirs = append(dirs, filepath.Join(root, p))
	}
	return checkDirs(t, l, dirs...)
}

// writeExport writes the records of env to a file, and returns its name.
func writeExport(t *testing.T, recs []kernel.Record) string {
	t.Helper()
	name := filepath.Join(t.TempDir(), "x.gpx")
	var b bytes.Buffer
	if err := export.Write(&b, recs); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(name, b.Bytes(), 0o644); err != nil {
		t.Fatal(err)
	}
	return name
}

// verify runs gpverify, and returns the exit status and its output.
func verify(args ...string) (int, string, string) {
	var out, errs bytes.Buffer
	code := run(args, &out, &errs)
	return code, out.String(), errs.String()
}

// TestStd verifies the export of std/... and the examples, and finds the
// same axioms for each package of std/ as the elaborator does, which
// std/std_test.go checks against those allowed.
func TestStd(t *testing.T) {
	if testing.Short() {
		t.Skip("checks std/...")
	}
	fset := syntax.NewFileSet()
	l := &module.Loader{Fset: fset, Diags: diag.NewList(fset), Std: os.DirFS("../../std")}
	var dirs []string
	err := filepath.WalkDir("../../std", func(p string, d fs.DirEntry, err error) error {
		if err != nil || !d.IsDir() {
			return err
		}
		if d.Name() == "prelude" || d.Name() == "testdata" {
			return filepath.SkipDir
		}
		if m, _ := filepath.Glob(filepath.Join(p, "*.gp")); len(m) > 0 {
			dirs = append(dirs, p)
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	env := checkDirs(t, l, append(dirs, "../../examples")...)
	recs := env.Records()
	file := writeExport(t, recs)
	code, out, errs := verify(file)
	if code != 0 || !strings.Contains(out, "ok") {
		t.Fatalf("exit %d: %s%s", code, out, errs)
	}

	replayed, err := replay(recs, limit.New(0))
	if err != nil {
		t.Fatal(err)
	}
	byPkg := map[string][2]map[string]bool{}
	for _, r := range recs {
		pkg := r.Name.Pkg()
		if !strings.HasPrefix(pkg, "std/") || pkg == "std/prelude" {
			continue
		}
		if byPkg[pkg][0] == nil {
			byPkg[pkg] = [2]map[string]bool{{}, {}}
		}
		for _, a := range elab.Axioms(env, r.Name) {
			byPkg[pkg][0][a.String()] = true
		}
		for _, a := range axiomsOf(replayed, r.Name) {
			byPkg[pkg][1][a] = true
		}
	}
	if len(byPkg) < 10 {
		t.Fatalf("only %d packages of std/", len(byPkg))
	}
	for pkg, sets := range byPkg {
		if !mapsEqual(sets[0], sets[1]) {
			t.Errorf("%s: the elaborator finds %v, gpverify %v", pkg, keys(sets[0]), keys(sets[1]))
		}
	}
	// And through the command line.
	code, out, _ = verify("-axioms", file, `"std/classical".Em`)
	if code != 0 || !strings.Contains(out, `"std/classical".Em: "std/classical".Choice "std/logic".Propext "std/prelude".Quot.Sound`) {
		t.Errorf("exit %d: %s", code, out)
	}
}

func mapsEqual(a, b map[string]bool) bool {
	return slices.Equal(keys(a), keys(b))
}

func keys(m map[string]bool) []string {
	var out []string
	for k := range m {
		out = append(out, k)
	}
	slices.Sort(out)
	return out
}

// The package of TestShow and TestExpect.
const pkgA = `package a

type Color struct {
	R, G Nat
}

func Double(n Nat) Nat { n + n }

axiom Magic(p Prop) p

theorem DoubleTwo() Double(2) == 4 { rfl }

theorem Cheat() 1 == 2 { exact Magic(1 == 2) }
`

func TestShow(t *testing.T) {
	env := checkModule(t, map[string]string{"a/a.gp": pkgA}, "a")
	file := writeExport(t, env.Records())
	code, out, errs := verify("-show", file, `"example.com/x/a".Double`, `"example.com/x/a".DoubleTwo`, `"example.com/x/a".Color`, `"example.com/x/a".Magic`)
	want := `x.gpx: ok, N records
def "example.com/x/a".Double : Nat → Nat :=
  λ(n : Nat). Nat.Add n n
theorem "example.com/x/a".DoubleTwo : Eq[1] Nat ("example.com/x/a".Double 2) 4
inductive "example.com/x/a".Color : Type
  | "example.com/x/a".Color.Mk : Nat → Nat → "example.com/x/a".Color
axiom "example.com/x/a".Magic : Π(p : Prop). p
`
	out = strings.Replace(out, file, "x.gpx", 1)
	out = strings.Join(append([]string{"x.gpx: ok, N records"}, strings.Split(out, "\n")[1:]...), "\n")
	if code != 0 || out != want {
		t.Errorf("exit %d, errors %q, output:\n%s\nwant:\n%s", code, errs, out, want)
	}
	code, out, _ = verify("-axioms", file, `"example.com/x/a".Cheat`, `"example.com/x/a".DoubleTwo`)
	if code != 0 || !strings.Contains(out, `"example.com/x/a".Cheat: "example.com/x/a".Magic`+"\n") ||
		!strings.Contains(out, `"example.com/x/a".DoubleTwo: none`+"\n") {
		t.Errorf("exit %d: %s", code, out)
	}
}

// TestExpect compares the export of proofs with that of their statements.
func TestExpect(t *testing.T) {
	stmts := `package a

func Double(n Nat) Nat { n + n }

theorem DoubleTwo() Double(2) == 4 { sorry }

theorem AddZero(n Nat) n + 0 == n { sorry }
`
	proofs := `package a

func Double(n Nat) Nat { n + n }

theorem DoubleTwo() Double(2) == 4 { rfl }

theorem AddZero(n Nat) n + 0 == n { rfl }

theorem Extra() 1 == 1 { rfl }
`
	ref := writeExport(t, checkModule(t, map[string]string{"a/a.gp": stmts}, "a").Records())
	good := writeExport(t, checkModule(t, map[string]string{"a/a.gp": proofs}, "a").Records())
	if code, out, errs := verify("-expect", ref, good); code != 0 || !strings.Contains(out, "as "+ref) {
		t.Fatalf("exit %d: %s%s", code, out, errs)
	}
	for _, c := range []struct{ name, src, diff string }{
		{"statement", strings.Replace(proofs, "n + 0 == n { rfl }", "0 + n == n { omega }", 1), `"example.com/x/a".AddZero: a different statement`},
		{"definition", strings.Replace(proofs, "{ n + n }", "{ 2 * n }", 1), `"example.com/x/a".Double: a different value`},
		{"missing", strings.Replace(proofs, "theorem AddZero(n Nat) n + 0 == n { rfl }", "", 1), `"example.com/x/a".AddZero: not declared`},
	} {
		bad := writeExport(t, checkModule(t, map[string]string{"a/a.gp": c.src}, "a").Records())
		code, _, errs := verify("-expect", ref, bad)
		if code != 1 || !strings.Contains(errs, c.diff) {
			t.Errorf("%s: exit %d: %s", c.name, code, errs)
		}
	}
}

// TestUsage: bad command lines and files.
func TestUsage(t *testing.T) {
	env := checkModule(t, map[string]string{"a/a.gp": pkgA}, "a")
	file := writeExport(t, env.Records())
	bad := filepath.Join(t.TempDir(), "bad.gpx")
	os.WriteFile(bad, []byte("goproof-export 1\nfrob\n"), 0o644)
	for _, c := range []struct {
		args []string
		code int
		msg  string
	}{
		{nil, 2, "usage"},
		{[]string{"-frob", file}, 2, "flag provided but not defined"},
		{[]string{"-show", file}, 2, "-show needs names"},
		{[]string{file, `"p.A`}, 2, "bad name"},
		{[]string{filepath.Join(t.TempDir(), "none.gpx")}, 2, "no such file"},
		{[]string{bad}, 2, "line 2: unknown record"},
		{[]string{file, `"example.com/x/a".Nope`}, 1, "is not declared"},
	} {
		code, _, errs := verify(c.args...)
		if code != c.code || !strings.Contains(errs, c.msg) {
			t.Errorf("%v: exit %d: %s", c.args, code, errs)
		}
	}
}

// TestDeps: the verifier imports only the kernel, the reader, and the
// guard.
func TestDeps(t *testing.T) {
	out, err := exec.Command("go", "list", "-deps", ".").Output()
	if err != nil {
		t.Skip("go list:", err)
	}
	for _, p := range strings.Fields(string(out)) {
		if strings.HasPrefix(p, "goproof/") && !slices.Contains([]string{"goproof/kernel", "goproof/export", "goproof/limit", "goproof/cmd/gpverify"}, p) {
			t.Errorf("gpverify imports %s", p)
		}
	}
}
