package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"goproof/export"
	"goproof/kernel"
)

// exportModule writes a module with packages a, b importing a, s with a
// sorry, and e with an error.
func exportModule(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	files := map[string]string{
		"goproof.mod": "module example.com/x\n",
		"a/a.gp":      "package a\n\nfunc Double(n Nat) Nat { n + n }\n\ntheorem DoubleTwo() Double(2) == 4 { rfl }\n",
		"b/b.gp":      "package b\n\nimport \"example.com/x/a\"\n\ntheorem One() a.Double(1) == 2 { rfl }\n\n#eval a.Double(3)\n",
		"s/s.gp":      "package s\n\ntheorem Hard(n Nat) n == n + 0 { sorry }\n",
		"e/e.gp":      "package e\n\ntheorem Wrong() 1 == 2 { rfl }\n",
	}
	for name, src := range files {
		p := filepath.Join(root, name)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return root
}

// runExport runs goproof export with args, and returns the exit status,
// the standard output, and the standard error.
func runExport(args ...string) (int, string, string) {
	var out, errs bytes.Buffer
	code := run(append([]string{"export"}, args...), nil, &out, &errs)
	return code, out.String(), errs.String()
}

// replayExport reads an export and replays it into a new environment.
func replayExport(t *testing.T, data []byte) *kernel.Env {
	t.Helper()
	recs, err := export.Read(bytes.NewReader(data))
	if err != nil {
		t.Fatal(err)
	}
	if len(recs) == 0 || recs[0].Kind != kernel.RecInitNat {
		t.Fatal("the export does not start with initnat")
	}
	env := kernel.NewEnv()
	for _, r := range recs {
		if err := env.Replay(r); err != nil {
			t.Fatalf("%s: %v", r.Name, err)
		}
	}
	return env
}

func TestExport(t *testing.T) {
	root := exportModule(t)
	out := filepath.Join(t.TempDir(), "b.gpx")
	code, stdout, stderr := runExport("-o", out, filepath.Join(root, "b"))
	if code != 0 || stdout != "" || stderr != "" {
		t.Fatalf("exit %d, output %q, errors %q", code, stdout, stderr)
	}
	data, err := os.ReadFile(out)
	if err != nil {
		t.Fatal(err)
	}
	env := replayExport(t, data)
	for _, n := range []kernel.Name{kernel.MkName("example.com/x/a", "Double"), kernel.MkName("example.com/x/b", "One")} {
		if _, ok := env.Lookup(n); !ok {
			t.Errorf("%s is not in the export", n)
		}
	}
	// To standard output, the same.
	code, stdout, _ = runExport(filepath.Join(root, "b"))
	if code != 0 || stdout != string(data) {
		t.Errorf("standard output differs from the file: exit %d", code)
	}
}

// TestExportCache: an export from the cache is the same as one from
// elaboration.
func TestExportCache(t *testing.T) {
	root := exportModule(t)
	b := filepath.Join(root, "b")
	_, fresh, _ := runExport("-cache=false", b)
	runExport(b) // fills the cache
	hits := cacheHits
	code, cached, _ := runExport(b)
	if code != 0 || cacheHits-hits != 2 {
		t.Fatalf("exit %d, %d cache hits", code, cacheHits-hits)
	}
	if cached != fresh {
		t.Error("the export from the cache differs")
	}
}

func TestExportSorry(t *testing.T) {
	root := exportModule(t)
	code, stdout, stderr := runExport(filepath.Join(root, "s"))
	if code != 0 || !strings.Contains(stderr, "sorry") {
		t.Fatalf("exit %d, errors %q", code, stderr)
	}
	replayExport(t, []byte(stdout))
}

func TestExportError(t *testing.T) {
	root := exportModule(t)
	out := filepath.Join(t.TempDir(), "e.gpx")
	code, stdout, stderr := runExport("-o", out, filepath.Join(root, "a"), filepath.Join(root, "e"))
	if code != 1 || stdout != "" || !strings.Contains(stderr, "nothing exported") {
		t.Fatalf("exit %d, output %q, errors %q", code, stdout, stderr)
	}
	if _, err := os.Stat(out); err == nil {
		t.Error("a file was written")
	}
	if code, _, _ := runExport("-frob"); code != 2 {
		t.Errorf("a bad flag: exit %d", code)
	}
}
