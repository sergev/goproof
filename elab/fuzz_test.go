package elab

import (
	"time"

	"bytes"
	"goproof/limit"
	"io"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/syntax"
)

// FuzzCheck checks that the elaborator never panics, that the kernel
// accepts every declaration that the elaborator accepted (a rejection is
// reported as an internal error), and that no metavariable is left in
// them (strict mode panics if one reaches the kernel), and that every
// function compiled by recursion has its unfolding equation (§8.6).
func FuzzCheck(f *testing.F) {
	var names []string
	for _, pattern := range []string{"testdata/*.gp", "../examples/*.gp", "../examples/exercises/*.gp", "../examples/testdata/errors/*.gp", "../std/*/*.gp"} {
		more, _ := filepath.Glob(pattern)
		names = append(names, more...)
	}
	for _, name := range names {
		// Files that need the memory or time guard, which the fuzzer has
		// not.
		if src, err := os.ReadFile(name); err == nil && !bytes.HasPrefix(src, []byte("// errorcheck -")) {
			f.Add(src)
		}
	}
	f.Fuzz(func(t *testing.T, src []byte) {
		fset, env, prelude := sharedPrelude(t)
		file, errs := syntax.ParseFile(fset, "fuzz.gp", src)
		if len(errs) > 0 {
			return
		}
		diags := diag.NewList(fset)
		// The guard of goproof check: a program may make the kernel reduce
		// without end, as a call that only an absurd hypothesis justifies.
		guard := limit.New(512 << 20)
		guard.Timeout = 10 * time.Second
		env.SetInterrupt(guard.Check)
		defer env.SetInterrupt(nil)
		pkg := Check(fset, []*syntax.SourceFile{file}, env, &Config{Universe: prelude, Out: io.Discard, Interrupt: guard.Check, Begin: guard.Begin}, diags)
		if pkg.Interrupted {
			return
		}
		for _, d := range diags.Diagnostics() {
			if strings.Contains(d.Msg, "internal error") {
				t.Fatalf("%s: %s", fset.Position(d.Pos), d.Msg)
			}
		}
		objs := slices.Collect(maps.Values(pkg.Scope))
		for _, ms := range pkg.Methods {
			objs = append(objs, slices.Collect(maps.Values(ms))...)
		}
		for _, obj := range objs {
			if obj.Kind == ObjFunc && obj.state == stateDone && obj.recursive && !obj.noUnfold && obj.Members["Unfold"] == nil {
				t.Fatalf("%s: no unfolding equation", obj.Name)
			}
		}
		for _, obj := range pkg.Scope {
			d, ok := env.Lookup(obj.KName)
			if !ok {
				continue
			}
			for _, p := range d.LevelParams() {
				if strings.HasPrefix(p, "?") {
					t.Fatalf("%s: level metavariable %s left", obj.Name, p)
				}
			}
			if d.Type().HasFVar() || d.Value() != nil && d.Value().HasFVar() {
				t.Fatalf("%s: free variable left", obj.Name)
			}
		}
	})
}
