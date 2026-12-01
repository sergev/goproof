package syntax

import (
	"bytes"
	"flag"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

var update = flag.Bool("update", false, "update golden files")

// TestGolden parses testdata/*.gp and compares the AST dumps, with
// positions, with testdata/*.golden.
func TestGolden(t *testing.T) {
	files, _ := filepath.Glob("testdata/*.gp")
	if len(files) == 0 {
		t.Fatal("no golden tests")
	}
	for _, name := range files {
		src, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		fset := NewFileSet()
		f, errs := ParseFile(fset, name, src)
		for _, e := range errs {
			t.Errorf("%s: %s", fset.Position(e.Pos), e.Msg)
		}
		var b bytes.Buffer
		Dump(&b, fset, f)
		golden := strings.TrimSuffix(name, ".gp") + ".golden"
		if *update {
			if err := os.WriteFile(golden, b.Bytes(), 0o644); err != nil {
				t.Fatal(err)
			}
			continue
		}
		want, err := os.ReadFile(golden)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(b.Bytes(), want) {
			t.Errorf("%s: AST differs from %s; run go test -update and inspect the diff", name, golden)
		}
	}
}
