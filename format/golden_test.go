package format

import (
	"bytes"
	"flag"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

var update = flag.Bool("update", false, "update golden files")

// TestGolden formats testdata/*.gp and compares the output with
// testdata/*.golden. check verifies the AST, comments, and idempotence.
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
		out := check(t, name, src)
		golden := strings.TrimSuffix(name, ".gp") + ".golden"
		if *update {
			if err := os.WriteFile(golden, out, 0o644); err != nil {
				t.Fatal(err)
			}
			continue
		}
		want, err := os.ReadFile(golden)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(out, want) {
			t.Errorf("%s: got\n%s\nwant\n%s", name, out, want)
		}
	}
}
