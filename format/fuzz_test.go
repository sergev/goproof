package format

import (
	"os"
	"path/filepath"
	"testing"

	"goproof/syntax"
)

// FuzzFormat checks that every input the parser accepts formats to source
// with the same AST and comments, and that formatting is idempotent.
func FuzzFormat(f *testing.F) {
	files, _ := filepath.Glob("../examples/*.gp")
	more, _ := filepath.Glob("testdata/*.gp")
	for _, name := range append(files, more...) {
		if src, err := os.ReadFile(name); err == nil {
			f.Add(src)
		}
	}
	f.Fuzz(func(t *testing.T, src []byte) {
		_, errs := syntax.ParseFile(syntax.NewFileSet(), "fuzz.gp", src)
		for _, e := range errs {
			if !e.Warning {
				return
			}
		}
		check(t, "fuzz.gp", src)
	})
}
