package elab

import (
	"sync"
	"testing"

	"goproof/kernel"
	"goproof/syntax"
)

// The prelude, loaded once for the tests that check a package on it: each
// gets a clone of its file set, and the environment truncated back to it.
var shared struct {
	once    sync.Once
	fset    *syntax.FileSet
	env     *kernel.Env
	prelude *Package
	n       int
	err     error
}

// sharedPrelude returns a file set and an environment with the prelude
// only, and the prelude. Tests that use it must not run in parallel.
func sharedPrelude(t testing.TB) (*syntax.FileSet, *kernel.Env, *Package) {
	shared.once.Do(func() {
		shared.fset = syntax.NewFileSet()
		shared.env = kernel.NewEnv()
		shared.prelude, shared.err = LoadPrelude(shared.fset, shared.env)
		shared.n = len(shared.env.Records())
	})
	if shared.err != nil {
		t.Fatal(shared.err)
	}
	shared.env.Truncate(shared.n)
	return shared.fset.Clone(), shared.env, shared.prelude
}
