package elab

import (
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

// FuzzCheck checks that the elaborator never panics, and that the kernel
// accepts every declaration that the elaborator accepted: a rejection is
// reported as an internal error.
func FuzzCheck(f *testing.F) {
	var names []string
	for _, pattern := range []string{"testdata/*.gp", "../examples/*.gp", "../examples/errors/*.gp"} {
		more, _ := filepath.Glob(pattern)
		names = append(names, more...)
	}
	for _, name := range names {
		if src, err := os.ReadFile(name); err == nil {
			f.Add(src)
		}
	}
	f.Fuzz(func(t *testing.T, src []byte) {
		fset := syntax.NewFileSet()
		file, errs := syntax.ParseFile(fset, "fuzz.gp", src)
		if len(errs) > 0 {
			return
		}
		env := kernel.NewEnv()
		prelude, err := LoadPrelude(fset, env)
		if err != nil {
			t.Fatal(err)
		}
		diags := diag.NewList(fset)
		Check(fset, []*syntax.SourceFile{file}, env, &Config{Universe: prelude, Out: io.Discard}, diags)
		for _, d := range diags.Diagnostics() {
			if strings.Contains(d.Msg, "internal error") {
				t.Fatalf("%s: %s", fset.Position(d.Pos), d.Msg)
			}
		}
	})
}
