package cache

import (
	"os"
	"testing"

	"goproof/diag"
	"goproof/elab"
	"goproof/kernel"
	"goproof/module"
	"goproof/syntax"
)

// checkStd checks the standard package dir into env, after the prelude,
// and returns the records it added.
func checkStd(t testing.TB, env *kernel.Env, dir string) []kernel.Record {
	t.Helper()
	fset := syntax.NewFileSet()
	diags := diag.NewList(fset)
	prelude, err := elab.LoadPrelude(fset, env)
	if err != nil {
		t.Fatal(err)
	}
	l := &module.Loader{Fset: fset, Diags: diags, Std: os.DirFS("../std")}
	l.LoadDir("../std/" + dir)
	n := len(env.Records())
	checked := map[string]*elab.Package{}
	for _, p := range l.Order() {
		imports := map[string]*elab.Package{}
		for _, imp := range p.Imports {
			imports[imp.Path] = checked[imp.Path]
		}
		checked[p.Path] = elab.Check(fset, p.Files, env, &elab.Config{Path: p.Path, Universe: prelude, Imports: imports}, diags)
	}
	for _, d := range diags.Diagnostics() {
		t.Fatal(d.Msg)
	}
	return env.Records()[n:]
}

func TestRecordsRoundTrip(t *testing.T) {
	env := kernel.NewEnv()
	recs := checkStd(t, env, "list")
	data, err := EncodeRecords(recs)
	if err != nil {
		t.Fatal(err)
	}
	back, err := DecodeRecords(data)
	if err != nil {
		t.Fatal(err)
	}
	if len(back) != len(recs) {
		t.Fatalf("%d records, want %d", len(back), len(recs))
	}
	fresh := kernel.NewEnv()
	if _, err := elab.LoadPrelude(syntax.NewFileSet(), fresh); err != nil {
		t.Fatal(err)
	}
	for _, r := range back {
		if err := fresh.Replay(r); err != nil {
			t.Fatalf("replay %s: %v", r.Name, err)
		}
	}
	for _, r := range recs {
		a, _ := env.Lookup(r.Name)
		b, ok := fresh.Lookup(r.Name)
		if !ok || !kernel.Equal(a.Type(), b.Type()) {
			t.Errorf("%s differs", r.Name)
		}
	}
	t.Logf("%d records, %d bytes", len(recs), len(data))
}

// TestRecordsCorrupt decodes damaged encodings: each is an error, or
// records that replay rejects or accepts, but never a panic.
func TestRecordsCorrupt(t *testing.T) {
	env := kernel.NewEnv()
	recs := checkStd(t, env, "eq")
	data, err := EncodeRecords(recs)
	if err != nil {
		t.Fatal(err)
	}
	for i := 0; i < len(data); i += max(1, len(data)/200) {
		bad := append([]byte(nil), data...)
		bad[i] ^= 0x5a
		back, err := DecodeRecords(bad)
		if err != nil {
			continue
		}
		fresh := kernel.NewEnv()
		if _, err := elab.LoadPrelude(syntax.NewFileSet(), fresh); err != nil {
			t.Fatal(err)
		}
		for _, r := range back {
			if fresh.Replay(r) != nil {
				break
			}
		}
	}
	if _, err := DecodeRecords(data[:len(data)/2]); err == nil {
		t.Error("a truncated encoding decodes")
	}
}

// TestRecordsBuiltin: a package's records come after the prelude's, so
// built-in records are never stored.
func TestRecordsBuiltin(t *testing.T) {
	for _, k := range []kernel.RecordKind{kernel.RecInitNat, kernel.RecInitString, kernel.RecQuot} {
		if _, err := EncodeRecords([]kernel.Record{{Kind: k}}); err == nil {
			t.Errorf("kind %d encoded", k)
		}
	}
}
