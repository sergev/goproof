package export

import (
	"bytes"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"goproof/diag"
	"goproof/elab"
	"goproof/kernel"
	"goproof/module"
	"goproof/syntax"
)

// checked returns the records of the prelude, std/..., and the examples,
// checked once for the tests.
var checked = sync.OnceValues(func() ([]kernel.Record, error) {
	fset := syntax.NewFileSet()
	diags := diag.NewList(fset)
	env := kernel.NewEnv()
	prelude, err := elab.LoadPrelude(fset, env)
	if err != nil {
		return nil, err
	}
	l := &module.Loader{Fset: fset, Diags: diags, Std: os.DirFS("../std")}
	err = filepath.WalkDir("../std", func(path string, d fs.DirEntry, err error) error {
		if err != nil || !d.IsDir() {
			return err
		}
		if d.Name() == "prelude" || d.Name() == "testdata" {
			return filepath.SkipDir
		}
		if m, _ := filepath.Glob(filepath.Join(path, "*.gp")); len(m) > 0 {
			l.LoadDir(path)
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	l.LoadDir("../examples")
	pkgs := map[string]*elab.Package{}
	for _, p := range l.Order() {
		imports := map[string]*elab.Package{}
		for _, imp := range p.Imports {
			imports[imp.Path] = pkgs[imp.Path]
		}
		pkgs[p.Path] = elab.Check(fset, p.Files, env, &elab.Config{Path: p.Path, Universe: prelude, Imports: imports}, diags)
	}
	if diags.ErrorCount() > 0 {
		var b strings.Builder
		diags.Print(&b, false)
		return nil, &kernel.Error{Msg: b.String()}
	}
	return env.Records(), nil
})

func records(t *testing.T) []kernel.Record {
	t.Helper()
	recs, err := checked()
	if err != nil {
		t.Fatal(err)
	}
	return recs
}

// TestRoundTrip writes the records of std/... and the examples, reads
// them back, and replays them into a new environment.
func TestRoundTrip(t *testing.T) {
	recs := records(t)
	var b bytes.Buffer
	start := time.Now()
	if err := Write(&b, recs); err != nil {
		t.Fatal(err)
	}
	written := time.Since(start)
	data := b.Bytes()
	start = time.Now()
	back, err := Read(bytes.NewReader(data))
	if err != nil {
		t.Fatal(err)
	}
	read := time.Since(start)
	if len(back) != len(recs) {
		t.Fatalf("%d records, read %d", len(recs), len(back))
	}
	for i := range recs {
		if !recordEqual(recs[i], back[i]) {
			t.Fatalf("record %d (%s) differs", i, recs[i].Name)
		}
	}
	start = time.Now()
	env := kernel.NewEnv()
	for _, r := range back {
		if err := env.Replay(r); err != nil {
			t.Fatalf("%s: %v", r.Name, err)
		}
	}
	t.Logf("%d records, %d bytes, %d lines; write %v, read %v, replay %v",
		len(recs), len(data), bytes.Count(data, []byte("\n")), written, read, time.Since(start))
	// Writing again gives the same bytes.
	var again bytes.Buffer
	if err := Write(&again, back); err != nil || !bytes.Equal(again.Bytes(), data) {
		t.Errorf("a second write differs (%v)", err)
	}
}

// recordEqual compares records, terms up to binder names.
func recordEqual(a, b kernel.Record) bool {
	if a.Kind != b.Kind || a.Name != b.Name || strings.Join(a.LevelParams, ",") != strings.Join(b.LevelParams, ",") ||
		a.NumParams != b.NumParams || !optEqual(a.Type, b.Type) || !optEqual(a.Value, b.Value) || len(a.Types) != len(b.Types) {
		return false
	}
	for i, x := range a.Types {
		y := b.Types[i]
		if x.Name != y.Name || !kernel.Equal(x.Type, y.Type) || len(x.Ctors) != len(y.Ctors) {
			return false
		}
		for j, c := range x.Ctors {
			if c.Name != y.Ctors[j].Name || !kernel.Equal(c.Type, y.Ctors[j].Type) {
				return false
			}
		}
	}
	return true
}

func optEqual(a, b *kernel.Expr) bool {
	if a == nil || b == nil {
		return a == b
	}
	return kernel.Equal(a, b)
}

// small is a short export: built-in records, and one of each other kind.
const small = `goproof-export 1
initnat
0 name "std/prelude" "Nat"
1 const 0
2 pi d "n" 1 1
3 bvar 0
4 lam d "n" 1 3
5 name "p" "Id"
def 5 2 4
6 zero
7 sort 6
8 name "p" "A"
axiom 8 7
9 const 5
10 nat 2
11 app 9 10
12 name "p" "T"
13 name "p" "T" "Mk"
14 param "u"
15 succ 14
16 sort 15
17 const 12 14
18 pi i "A" 16 17
inductive 0 1 "u"
type 12 16 1
ctor 13 18
`

func TestSmall(t *testing.T) {
	recs, err := Read(strings.NewReader(small))
	if err != nil {
		t.Fatal(err)
	}
	if len(recs) != 4 || recs[0].Kind != kernel.RecInitNat || recs[1].Kind != kernel.RecDefinition ||
		recs[2].Kind != kernel.RecAxiom || recs[3].Kind != kernel.RecInductive || recs[3].Name.String() != `"p".T` {
		t.Fatalf("records: %+v", recs)
	}
	var b bytes.Buffer
	if err := Write(&b, recs); err != nil {
		t.Fatal(err)
	}
	back, err := Read(&b)
	if err != nil {
		t.Fatal(err)
	}
	for i := range recs {
		if !recordEqual(recs[i], back[i]) {
			t.Errorf("record %d differs", i)
		}
	}
}

// TestMalformed: each input is rejected, with the line and message given.
func TestMalformed(t *testing.T) {
	h := Header + "\n"
	for _, c := range []struct{ in, err string }{
		{"", "line 1: empty file"},
		{"goproof-export 2\n", "line 1: not an export"},
		{h + "initnat", "line 2: the line does not end with a newline"},
		{h + "\n", "line 2: a field is missing"},
		{h + "1 zero\n", "line 2: entry 0 is expected"},
		{h + "0 zero\n0 zero\n", "line 3: entry 1 is expected"},
		{h + "00 zero\n", "line 2: a number has leading zeros"},
		{h + "0 succ 0\n", "line 2: entry 0 is not defined"},
		{h + "0 succ 5\n", "line 2: entry 5 is not defined"},
		{h + "0 zero\n1 sort 0\n2 app 1 0\n", "line 4: a term is expected"},
		{h + "0 zero\n1 const 0\n", "line 3: a name is expected"},
		{h + "0 zero\n1 sort 0\n2 sort 1\n", "line 4: a level is expected"},
		{h + "0 zero  \n", "line 2: extra fields"},
		{h + "0  zero\n", "line 2: fields must be separated by one space"},
		{h + "0 zero 1\n", "line 2: extra fields"},
		{h + "0 bvar -1\n", "line 2: a number is expected"},
		{h + "0 bvar 99999999999999999999\n", "line 2: number out of range"},
		{h + "0 nat 1x\n", "line 2: a number is expected"},
		{h + "0 str \"a\n", "line 2: bad string"},
		{h + "0 str 'a'\n", "line 2: a string is expected"},
		{h + "0 name \"p\"\n", "line 2: a name has no components"},
		{h + "0 name \"p\" \"a.b\"\n", "line 2: bad name component"},
		{h + "0 name \"p\" \"\"\n", "line 2: bad name component"},
		{h + "0 name \"p\\\"\" \"a\"\n", "line 2: bad package path"},
		{h + "0 zero\n1 sort 0\n2 lam x \"y\" 1 1\n", "line 4: bad binder info"},
		{h + "0 frob\n", "line 2: unknown entry"},
		{h + "frob\n", "line 2: unknown record"},
		{h + "initnat 1\n", "line 2: extra fields"},
		{h + "inductive 0 0\n", "line 2: an inductive group has no types"},
		{h + "inductive 0 1\n", "line 2: a type of the group is expected"},
		{h + "0 name \"p\" \"T\"\n1 zero\n2 sort 1\ninductive 0 1\ntype 0 2 1\n", "line 6: a constructor is expected"},
		{h + "0 name \"p\" \"T\"\n1 zero\n2 sort 1\ninductive 0 1\n3 zero\n", "line 6: a type of the group is expected"},
		{h + "0 name \"p\" \"A\"\naxiom 0\n", "line 3: a field is missing"},
	} {
		_, err := Read(strings.NewReader(c.in))
		if err == nil || !strings.HasPrefix(err.Error(), c.err) {
			t.Errorf("%q: got %v, want %q", c.in, err, c.err)
		}
	}
}

// TestDeps: the reader is trusted, and imports only the kernel.
func TestDeps(t *testing.T) {
	out, err := exec.Command("go", "list", "-deps", ".").Output()
	if err != nil {
		t.Skip("go list:", err)
	}
	for _, p := range strings.Fields(string(out)) {
		if strings.HasPrefix(p, "goproof/") && p != "goproof/kernel" && p != "goproof/export" {
			t.Errorf("export imports %s", p)
		}
	}
}
