# M9: Modules and tooling — tasks

M9 makes Goproof multi-package. A package imports others (§6.1), names their exported declarations (§6.3), and sees the methods they declare on its types (§6.5). Checked packages are cached, and `goproof check ./...` checks a whole tree. The standard library becomes one library: its packages import each other, which completes `std/classical` and removes the lemmas that M8 had to prove twice.

Design decisions:
- **Modules.** A module is a directory tree with a file `goproof.mod` at its root, which holds one line, `module <path>`, as Go's `go.mod` does. The import path of a package is the module path followed by the package's directory, relative to the root. Paths that start with `std/` name the standard library, which is embedded in the `goproof` binary. There are no versions and no downloads: an import resolves within its module, or to `std`.
- **A loader.** A new package, `module/`, finds the module root, resolves import paths to directories, parses packages, and orders them by their imports. An import cycle is an error at the import that closes it. The loader checks the packages in that order, in one kernel environment, with the prelude as the universe block. It replaces the per-package setup in `cmd/goproof`, and the tests use it too.
- **The trust boundary holds.** A cached package is not trusted. Its declarations are added through the kernel's `Add` methods again, and so checked again. The cache saves only the elaboration. A cache that does not check is ignored, and its package is elaborated again.
- **The cache records core declarations.** The kernel records the declarations that it adds, in order, with the arguments of each `Add` call. That is the only kernel change. The `.gpo` file of a package stores that record, its sources' hash and those of its imports, and the elaborator's view of the package: its objects, namespaces, methods, auxiliary types, and the flags of its functions. It lives in a cache directory (`$XDG_CACHE_HOME/goproof`, or `os.UserCacheDir`), keyed by import path.
- **Not in M9.** Imports for instances only (`import _ "…"`) wait for instances (M10), and are an error that names M10. The examples in `examples/` still use automation (M11), so they do not check as one package yet.

Do the tasks in order. Each one ends with something tested.

## T1. Modules and the loader
- [x] Specify modules in §6.1: `goproof.mod`, import paths, the standard library, and how the module root is found from a directory.
- [x] Add the package `module/`:
  - finding the module root;
  - resolving an import path to a directory of the module or of the embedded `std`;
  - parsing a package, and checking that its files have the same package clause;
  - ordering the packages by their imports, and reporting a cycle at its import.
- [x] Embed all of `std/` in the binary, not only the prelude.
- Done when: unit tests over module trees in `module/testdata` resolve imports, order packages, and report cycles and missing packages.

## T2. Imports in the elaborator
- [ ] Declare each import's name in its file's scope: the package name, an alias, or with `.`, the package's exported names themselves. Remove the M9 error for imports.
- [ ] Selectors `pkg.Name` (§5.1, rule 1) name exported declarations only. An unexported name is an error that says so (§6.3).
- [ ] Report an unused import (§6.1), and an import for instances only as M10.
- [ ] Dependency order (§6.2) ignores names of other packages: they are checked already.
- [ ] The printer qualifies names of other packages by their package name.
- Done when: test modules use plain, aliased, and dot imports, and the errors are reported.

## T3. Methods across packages
- [ ] A method declared in another package on a type is visible where that package is imported (§6.5): `x.f` and `T.f` find it, and so do `rewrite`, `unfold`, and the equation namespaces (`T.f.Eq1`).
- [ ] Two visible methods of the same name on a type make `x.f` ambiguous, an error; `pkg.T.f` names one of them.
- [ ] The auxiliary types of nested inductive types (§6.7.2), and their conversions, work across packages: `Package.Nested` merges the imports'.
- Done when: test modules declare methods on prelude types in several packages and use them, and the ambiguity is reported.

## T4. Checking a tree
- [ ] `goproof check` loads through `module/`: `goproof check dir` checks one package, `goproof check ./...` every package below the current directory, `goproof check std/...` the standard library.
- [ ] Directives print their output in package order.
- [ ] Add `examples/errors/modules.gp` to the list in `cmd/goproof/errorcheck_test.go`. Check the cases that need several packages: an unexported name, an import cycle, and an ambiguous method. Add them, as small modules, to `examples/errors`, and update its README.
- Done when: `goproof check ./std/...` passes, and the new negative examples report their errors.

## T5. The standard library as one library
- [ ] `std/list` and `std/int` import `std/nat`, and drop the lemmas they proved again.
- [ ] `std/classical` imports `std/logic`, and proves excluded middle (Diaconescu, from `Choice`, `Propext`, and `Quot.Sound`), then double negation and proof by contradiction.
- [ ] `std/std_test.go` checks the library through the loader: no errors, no `sorry`, and only the allowed axioms, now per declaration.
- [ ] Update §8.7, and the table of §6.13.
- Done when: `#axioms Em` shows `Choice`, `Propext`, and `Quot.Sound`, and the test passes.

## T6. Recording and replaying declarations
- [ ] The kernel records each declaration it adds, in order, with the arguments of its `Add` call (`AddAxiom`, `AddDefinition`, `AddTheorem`, `AddInductive`, and the built-ins).
- [ ] Encode and decode such a record, with the terms and levels in it, using the standard library only (`encoding/gob` or a format of our own).
- [ ] Replay a record into an environment through the `Add` methods, so that the kernel checks every declaration again.
- [ ] Kernel tests:
  - replaying a package's record gives the same declarations;
  - a record changed to an ill-typed one is rejected.
- Done when: the tests pass, and the kernel change is small.

## T7. The package cache
- [ ] Encode the elaborator's view of a checked package: objects, their kinds and kernel names, namespaces and members, methods, auxiliary types, and the flags of functions (`recursive`, `noUnfold`).
- [ ] Write a `.gpo` file per package after checking it, with the record of T6, the hash of its sources and of its imports' `.gpo` files, and a version of the checker.
- [ ] Load a package from its `.gpo` when the hashes match: replay its record through the kernel, and rebuild its view. On any failure, elaborate it again.
- [ ] A flag `-cache=false` turns the cache off.
- Done when:
  - a second `goproof check ./std/...` uses the cache and gives the same results;
  - changing a source checks its package and those that import it again;
  - a corrupted `.gpo` is ignored.

## T8. Tests
- [ ] Multi-package tests of the elaborator, with modules in `elab/testdata` or the loader's testdata.
- [ ] A fuzz target, or seeds, for the decoder of `.gpo` files: it never panics, and what it accepts the kernel checks.
- Done when:
  - `go test ./...` passes;
  - the examples are formatted;
  - a limited fuzz run (CLAUDE.md) finds nothing.

## T9. Review
- [ ] Review `module/`, `elab/`, and `kernel/` against spec §5.1, §6.1–§6.3, §6.5, and §8.9.
- [ ] Record in `doc/spec.md` the module file, the cache, and the commands.
- [ ] Update `Roadmap.md` if M9 moved anything. Update `CLAUDE.md` for `module/`, the cache, and the kernel's record.
- Done when:
  - `go vet ./...` and `go test ./...` pass;
  - the documents agree with the code.
