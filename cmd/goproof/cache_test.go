package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/syntax"
)

// copyTree copies the directory tree src to dst.
func copyTree(t *testing.T, src, dst string) {
	t.Helper()
	err := filepath.WalkDir(src, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(src, p)
		if d.IsDir() {
			return os.MkdirAll(filepath.Join(dst, rel), 0o755)
		}
		data, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(dst, rel), data, 0o644)
	})
	if err != nil {
		t.Fatal(err)
	}
}

// checkCached checks paths with the cache in dir, and returns the output, the
// diagnostics, and the cache hits.
func checkCached(t *testing.T, dir string, paths ...string) (string, string, int) {
	t.Helper()
	fset := syntax.NewFileSet()
	diags := diag.NewList(fset)
	var out bytes.Buffer
	hits := cacheHits
	if err := checkPaths(fset, paths, checkOptions{cacheDir: dir}, &out, diags); err != nil {
		t.Fatal(err)
	}
	var errs strings.Builder
	diags.Print(&errs, false)
	return out.String(), errs.String(), cacheHits - hits
}

func TestCache(t *testing.T) {
	tmp := t.TempDir()
	mod := filepath.Join(tmp, "m")
	copyTree(t, "../../elab/testdata/mods/m", mod)
	cdir := filepath.Join(tmp, "cache")
	target := filepath.Join(mod, "meth")

	out1, errs1, hits := checkCached(t, cdir, target)
	if errs1 != "" || hits != 0 {
		t.Fatalf("first run: %d hits, %s", hits, errs1)
	}
	out2, errs2, hits := checkCached(t, cdir, target)
	if out2 != out1 || errs2 != "" || hits != 2 {
		t.Errorf("second run: %d hits, output %q, want %q; %s", hits, out2, out1, errs2)
	}

	// A change to lib checks lib and meth, which imports it, again.
	lib := filepath.Join(mod, "lib", "lib.gp")
	src, _ := os.ReadFile(lib)
	os.WriteFile(lib, append(src, []byte("\nfunc Extra() Nat { 1 }\n")...), 0o644)
	_, errs3, hits := checkCached(t, cdir, target)
	if errs3 != "" || hits != 0 {
		t.Errorf("after a change: %d hits; %s", hits, errs3)
	}
	_, _, hits = checkCached(t, cdir, target)
	if hits != 2 {
		t.Errorf("after a change, again: %d hits", hits)
	}

	// Corrupted entries are ignored.
	files, _ := filepath.Glob(filepath.Join(cdir, "*.gpo"))
	for _, f := range files {
		data, _ := os.ReadFile(f)
		for i := 10; i < len(data); i += 97 {
			data[i] ^= 0x33
		}
		os.WriteFile(f, data, 0o644)
	}
	out4, errs4, _ := checkCached(t, cdir, target)
	if out4 != out1 || errs4 != "" {
		t.Errorf("corrupted cache: output %q; %s", out4, errs4)
	}
}

// TestMain keeps the tests' cache out of the user's cache directory.
func TestMain(m *testing.M) {
	dir, err := os.MkdirTemp("", "goproof-cache-")
	if err != nil {
		panic(err)
	}
	os.Setenv("GOPROOFCACHE", dir)
	code := m.Run()
	os.RemoveAll(dir)
	os.Exit(code)
}
