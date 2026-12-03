# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project state

Goproof is a proof assistant with Go-like syntax. It is based on dependent type theory, in the spirit of Lean 4. The language is specified in [doc/Language_Specification.md](doc/Language_Specification.md) ("the spec"), with examples in `examples/`. Implementation follows [Roadmap.md](Roadmap.md). The current milestone's tasks are in `todoN.md`, with task IDs `T1`, `T2`, and so on.

The spec is the source of truth for the language, and Roadmap.md for milestones (M1–M18 done; M19 in progress, in `todo19.md`; the next milestones come from its long-term items). Refer to milestones by ID (for example "M2 kernel"). When a design decision changes, update the spec, and Roadmap.md if it affects the plan.

## Fixed design decisions

- The checker is written in Go, as one Go module named `goproof`, with the CLI in `cmd/goproof`.
- The core theory is a Lean-like Calculus of Inductive Constructions:
  - universe levels with `max`/`imax`;
  - an impredicative, proof-irrelevant `Prop`;
  - inductive families with generated recursors;
  - definitional eta;
  - `Quot`.
- Goproof is for proofs only, with no code generation. Evaluation means kernel reduction (`#eval`/`#reduce`).
- Proofs are written mainly as `proof { ... }` tactic blocks, and plain proof terms are also accepted.
- Surface syntax follows Go:
  - Code lives in packages and uses `func`, `type`, `struct`, and `interface`, with automatic semicolon insertion and `gofmt`-style formatting.
  - Implicit arguments go in `[...]`, like Go generics.
  - An `interface` is a type class.
  - A `struct` is a single-constructor inductive type.
  - Source files use the `.gp` extension.
- Declarations follow Go:
  - names are exported if capitalized;
  - top-level declarations may appear in any order, and cycles are mutual recursion;
  - theorem bodies are tactic blocks;
  - instances are declared explicitly.

## Architecture: the trust boundary

Only `kernel/` is trusted. The parser (`syntax/`) and the elaborator (`elab/`), with its tactics, all produce core terms, and the cache (`cache/`) only replays them through the kernel. The kernel re-checks every declaration before adding it to the environment. Two consequences:

- Never add shortcuts that let the elaborator or tactics put declarations into the environment without kernel checking.
- Keep the kernel small. Unification, type class resolution, `switch` compilation, and termination checking belong in `elab/`, not in the kernel.

Kernel tests must include cases the kernel has to reject: non-positive inductive types, universe inconsistencies, and ill-typed terms.

The kernel (`kernel/`, about 3.5k lines) follows the Lean 4 kernel; [doc/Kernel.md](doc/Kernel.md) describes it, its interface with the elaborator, and the cache:
- **Terms and levels.** `expr.go` and `level.go` define terms and universe levels. Free variables carry their own type.
- **Environment.** `env.go` holds the environment; the `Add*` methods are the only way in.
- **Records.** `record.go`: the environment records the arguments of each `Add` call, in order, and each built-in (`InitNat`, first, `InitString`, `AddQuot`) as a record of its own, so that records rebuild the whole environment; `Replay` adds a record again, checked as before, and `Truncate` undoes the records from a point on, keeping them, before those kept already, until the next `Add`: `Readd` puts the first back unchecked if it equals a given record, which is sound since nothing else was added since. The cache and the language server rely on them.
- **Checking.** A `checker` per declaration does type inference (`check.go`), reduction (`reduce.go`), and definitional equality (`defeq.go`). Internal failures `panic(*Error)` and are recovered at the API boundary. Theorems unfold in one place only: ι-reduction unfolds a proof being eliminated until it is a constructor (`unfoldProof` in `rec.go`), so that well-founded recursion computes (spec §8.3). K-like eliminators (as of `Eq`) decide by the major's type first, without reducing the proof. The checker's caches (`cache.go`) hold every term that `whnf` passes through, so that values shared by `BRecOn` are reduced once, and start a new generation when full, so that long reductions run in bounded memory. `SetInterrupt` sets a function the checker calls every 4096 steps; its error fails the check (`goproof check`'s memory limit), so it can only reject.
- **Inductive types.** `inductive.go` checks inductive groups, and `rec.go` generates their eliminators.
- **Built-ins.** `nat.go` builds Nat, Bool, and literal arithmetic; `str.go` handles string literals; `quot.go` adds quotients.
- **API.** `api.go` gives the elaborator read access to terms and declarations, and a `TypeChecker` for open terms. It cannot add declarations.
- **Tests.** Tests build terms with the closure DSL in `kernel/dsl_test.go` and the test prelude in `kernel/prelude_test.go`.

The frontend follows Go's `go/scanner`, `go/parser`, and `go/printer`:
- **`syntax/`.** Positions and file sets (`pos.go`), tokens and the scanner (`token.go`, `scanner.go`, `literal.go`, `lookalike.go`), the AST (`ast.go`, as in `doc/ast.asdl`), and the parser (`parser.go`, `expr.go`, `block.go`, `decl.go`, `tactic.go`). Syntax errors `panic(bailout{})` and are recovered per top-level declaration. `confusables_table.go` is generated by `go generate`, which downloads Unicode data.
- **`diag/`.** GCC-style diagnostics (spec Appendix B).
- **`format/`.** The formatter. It writes cells for `text/tabwriter`, and keeps the source's line structure, so formatting is idempotent.
- **`elab/`.** The elaborator, described in [doc/Elaborator.md](doc/Elaborator.md). `Check` collects a package's declarations (`collect.go`), orders them by their dependencies (`order.go`), and elaborates each group: terms (`expr.go`, `app.go`, `ops.go`), declarations (`decl.go`, `inductive.go`, `vars.go` for `var`, `methods.go`), then directives (`directive.go`). `print.go` prints core terms in Goproof syntax. `LoadPrelude` elaborates `std/prelude`, embedded by the package `std`, as every package's universe block; `funext.gp`, which needs quotients, and `algebra.gp`, `ring.gp`, and `linarith.gp`, which use the whole prelude, tactics included, are checked in a second pass (`lateFiles`), after the kernel has added quotients; in it, names of the prelude resolve to the first pass (`objectPkg`).
  - **Derived constants** (`derived.go`): after each inductive group, `CasesOn`, `Below`, `BRecOn`, `NoConfusionType`, and `NoConfusion`, built from `T.Rec` and checked by the kernel. In the prelude, inductive types wait for `PUnit`, `PProd`, `Eq`, and `HEq`, which they need.
  - **Switch** (`switch.go`, `casetree.go`): a case's patterns become terms over pattern locals, and its body a function of them; pattern variables are metavariables until the scrutinee's type has determined what it can. The case tree splits the first column where the first row has a constructor, with `CasesOn`; it generalizes index variables and solves the other index equations with `NoConfusion` and `Eq.Rec`. Destructuring is a one-case switch.
  - **Recursion** (`decl.go`, `structural.go`, `wellfounded.go`, `recrewrite.go`): a recursive group's bodies are elaborated with each use of a member as a local of its own, recorded in `recOccs`; then the group is split by its real calls. Structural recursion compiles through `BRecOn`, and `decreasing` through `WellFounded.Fix`. Both rewrite the body with `rewriter`, which generalizes the `Below` or induction hypothesis at every `CasesOn` it mentions.
  - **Equations** (`equations.go`): after a recursive group is added, the leaf equations `f.Eq1`, … and `f.Unfold` of each function, from the case tree of its body, in the function's namespace. Structural ones are proved by `Eq.Refl`, well-founded ones by `WellFounded.FixEq`.
  - **Nested inductive types** (`nested.go`, `nestedconv.go`): each nested occurrence, as `List[Tree[A]]`, becomes an auxiliary type `Tree.List` of the group, which the printer shows as the occurrence; the kernel sees a mutual group. Conversions `ToList`/`OfList` and their inverse theorems are built from the eliminators.
  - **Tactics** (`tactic*.go`, described in [doc/Tactics.md](doc/Tactics.md)): a proof state is a list of goals, which are metavariables that only tactics assign; a tactic that introduces locals assigns its goal by delayed abstraction (`delay` in `meta.go`), resolved once the new goals are. `cases`, `if`, and destructuring split goals through the case tree of `switch` (`splitGoal`), `induction` through `T.Rec`, or an eliminator of the user's with `using`; `try` and `for` restore snapshots of the proof state. `clear`, `rename`, `specialize`, and `generalize` are in `tactic_context.go`; `subst`, `injection` (by `T.NoConfusion`), and `funext` in `tactic_equations.go`. `simp`, `rewrite`, and `unfold` run at their locations, `at h, |-` or `at *`, through `atLocations`. `trace` adds a note with the goals.
  - **Automation** (§7.8): `decide` (`tactic_decide.go`) evaluates the decision with the kernel; `simp` (`tactic_simp.go`, `@simp` sets in `simpset.go`) rewrites terms with `==` and propositions with `<->` proofs, so no axiom is needed, also under `forall`, `exists`, and implications; under function literals it uses `Funext`, and so `Quot.Sound`, last, after the rules at the head; `simp *` adds the hypotheses as rules, `simp?` notes the `simp only` call of the rules used, and `simp_linear.go` puts sums on `Nat` and `Int` in a normal form, proved by the prelude's `Term.NormEq`, and cancels common terms of comparisons, proved by `omega`; `omega` (`tactic_omega.go`) reifies facts into the prelude's `Term`s, finds a certificate in Go by the Omega test (`omega_search.go`: exact equalities, Pugh's modular step with variables kept out of the certificate, dark and grey shadows as `Step.Split`), and applies `CheckSound` (`std/prelude/omega.gp`), whose `Check` the kernel computes; `FuzzOmega` compares it with brute force; `ring` (`tactic_ring.go`) reflects both sides into `RingExpr`s and applies `RingCheckSound` or, in a ring, `RingCheckRSound` (`std/prelude/ring.gp`: sorted monomials with natural coefficients, a ring's terms as differences `p - n`), over the prelude's `CommSemiring` and `CommRing` (`algebra.gp`); `linarith` (`tactic_linarith.go`) refutes facts `0 <= e` or `0 < e` in a `LinearOrderedField` by Fourier–Motzkin with multipliers, and proves the contradiction with the lemmas of `linarith.gp` and `ring`; `auto` (`tactic_auto.go`) is a bounded search over the other tactics, to `auto(depth: n)`, with `@auto` hints (`Package.Autos`, in views), `simp` as its last step, and a cache of failed goals. `saturate` (`tactic_saturate.go`) reasons forward: `@forward` theorems and axioms (`Package.Forwards`, in views), listed lemmas, and hypotheses of function type fire on the facts to a fixpoint, with premises matched by `unify` or proved by `rfl`, `linarith`, or refutation, then the target is split, refuted, or proved by cases on derived disjunctions; it also proves the holes of `...` (`rest.go`) that no hypothesis does. The default proof of `decreasing` obligations ends with `omega` (`proveArith`), and large obligation proofs become auxiliary theorems `f._decreasingN`.
  - **Recursion on proofs** (`proofrec.go`): inductive predicates have no `BRecOn`, so a theorem recursing on a proof compiles through `T.Rec`, with calls on the immediate subproofs as induction hypotheses.
  - **Metavariables** (`meta.go`) are free variables owned by the elaborator, with a per-declaration assignment table; level metavariables are level parameters named `?…`. Abstracting a local raises the metavariables that may depend on it. `refresh` gives the kernel copies of locals whose types have assignments, since free variables keep the types they were created with. No metavariable may reach an `Add` method: `finish` settles a declaration's terms, and `closed` checks.
  - **Unification** (`unify.go`) handles metavariables itself (patterns, lazy δ by height, η, proof irrelevance, offsets on `Nat`, levels), defers to the kernel's `IsDefEq` for terms without them, and postpones the rest. Terms that need a known expected type wait in `postpone.go`.
  - **Embedding** (`embed.go`): an embedded structure is a field named after its type; common ancestors are stored once, and a merged parent `S.P` is a generated function. Promoted fields are found through the ancestors.
  - **Classes** (`class.go`): an interface is a structure marked as a class, as is an inductive type marked `@class` (`Decidable`). Each member is a package-level definition `I.m` taking the instance as a `BInstImplicit` argument; the laws state earlier members as these definitions, not as projections.
  - **Instances** (`instance.go`, `resolve.go`): an instance is a definition registered in its package, carried by views. An instance-implicit argument is a metavariable with a pending problem, solved once its class's arguments are known, at the latest when the declaration is finished, by a depth-first search over locals, declared instances, and their ancestors, in the order of §6.8. Instances of the package are ordered before other declarations, then its `@simp` theorems. Derived instances come after all declared ones of their priority, and a class argument that does not unify waits for the instance parameters the earlier ones determine (`unifyPending`). `resolveNow` solves at once, with metavariables as outputs (`Coe`, `Index`, `Trans`, `WellFoundedRelation`).
  - **Decidable equality** (`deceq.go`): after a structure is added, `S.DecidableEq` is derived, silently skipped if a field has no decidable equality; its proof is simp's `ctorEq` on the eta-expanded equation.
  - **Deriving** (`derive.go`): `@derive(DecidableEq, Inhabited)` writes Goproof source for `T.DecEq` and the instances `T.DecidableEq` and `T.Inhabited` from the kernel's view of the type, parses it, and elaborates it as the user's code right after the type; a failure becomes an error at the attribute.
  - **Notation through classes**: operators, numerals, coercions, and index notation (`ops.go`, `app.go`); `if` and `decide` (`if.go`); `calc` (`tactic_calc.go`). On `Nat`, operators and numerals keep the kernel's functions.
  - **Info** (`info.go`): with `Config.Info`, each tactic run, the block of each proof, and each case clause is recorded with its span and its goals before and after, printed at once; and each name and expression elaborated (`Terms`), with its object, local, or package and its type, printed on demand by `TermInfo.Type`. A proof taken over by `reuse.go` copies its records from `Prev.Info`, moved. Views carry the file and offset of each object (`Object.Location`). `TestInfo` compares those of `testdata/tactics.gp` with `testdata/tactics.info`.
  - **Checking again** (`reuse.go`): with `Config.Prev`, every add goes through `addTheorem`, `addDefinition`, …, which try `Env.Readd` first, and a non-recursive theorem whose `proofKey` (its source, the vars in scope, its file's imports, the package's `@simp` theorems and instances so far) is the previous one's takes its proof from the next record kept, without running its tactics. The first declaration that differs ends it. An interrupted `Check` returns its partial package, with `Interrupted` set.
  - **Errors** `panic(bailout{})`. `check` and `typ` recover with an error term (a metavariable) so that independent errors in one declaration are all reported; `protect` recovers per declaration. Every error inside a tactic shows its goals (`noteTacticGoals`); a type mismatch notes the first subterms that differ (`firstDiff`); metavariables name their origin; unknown names get "did you mean" (`suggest.go`); with `Config.Verbose` (`goproof check -v`), `auto`, `simp`, and `omega` note what they tried.
- **`std/`.** The standard library in Goproof: the prelude (`std/prelude`) and the packages `std/<name>`, all embedded by `std.go`; `std/README.md` is the guide to where things go, naming, `@simp`, and axioms. The prelude holds the laws of `Nat` and `Int` (`nat_*.gp`, `int_*.gp`) and the library of automation, since tactics' proofs must work in every package. They import each other. `std/std_test.go` checks each with its imports: no errors, no `sorry`, and no axioms but those the package allows.
- **`module/`.** The loader: `goproof.mod` and the module root, import paths resolved to directories of the module or to the standard library, and packages ordered by their imports, with cycles reported. `Overlay` holds the contents of open documents, read instead of the files on disk.
- **Imports in `elab/`** (`imports.go`): file scopes with import names and dot imports, `pkg.Name` for exported names only, `pkg.T.f` for a method of another package, unused imports. Methods that imported packages declare on a type are visible on it (`methods.go`); two of a name are ambiguous. `view.go` exports a package's names and namespaces as a `View`, and `Restore` rebuilds them.
- **`cache/`.** Untrusted. It encodes kernel records and views as `.gpo` entries, keyed by a hash of the sources and of the imports' keys; `goproof check` replays them through the kernel, and elaborates again if that fails.
- **`lsp/`.** The language server, described in [doc/Editor.md](doc/Editor.md): framing and JSON-RPC by hand (`jsonrpc.go`), the server's life cycle and dispatch by method (`server.go`, `handlers`), the open documents with conversion between byte offsets and LSP positions, in UTF-16 or UTF-8 (`document.go`), and the workspace (`workspace.go`), a goroutine that owns the environment: after a pause in typing, it checks the package of each changed document with the open documents as the loader's overlay, keeps the imports checked (from the `.gpo` cache) for the next check as long as their keys hold, then checks the packages of open documents that import it, and publishes diagnostics. The package checked last is `Config.Prev` of its next check, also when that check was canceled (`KeepProofs`); after each group the worker updates the goals' snapshot (`Config.Checked`), and past `maxParsed` bytes of sources or half the memory limit it starts afresh. `TestResponsiveness` types into proofs and times the goals. After each check, the worker keeps per file the text checked and its tactics' goals (`goals.go`, `fileSnapshot`), which `goproof/goals` reads; requests in `async` run in a goroutine and wait for the checks scheduled. Hover and definition (`hover.go`) print types on the worker (`workspace.do`), find doc comments by parsing the declaring file, and point into `std/` through a read-only copy of the embedded library in the cache directory (`stdDirectory`). Completion and formatting are in `complete.go`; after a dot that the last check did not see, completion takes the receiver from the text. `TestIncremental` compares checks after sequences of edits with fresh ones; `BenchmarkEdit` times them. A change cancels the check running through its `limit.Guard`. Files in `testdata` are checked alone, as `errorcheck_test.go` does. A panic in a handler becomes an internal error of its request, and one in a check starts a new environment. Tests drive a server over pipes (`client` in `server_test.go`); `TestErrorFiles` opens the files of `examples/testdata/errors/` and matches their marks; `FuzzLSP` runs the server on arbitrary input.
- **`vscode/`.** The VS Code extension, plain JavaScript: a TextMate grammar, whose keywords and tactics `syntax/grammar_test.go` compares with `syntax.Keywords` and `syntax.TacticNames`, the client through `vscode-languageclient`, and the goal panel (`extension.js`). `make vscode` packages it (needs npm); `npm test` there runs `test/smoke.js`, a session with `goproof lsp`.
- **`export/`.** The export format (`.gpx`, described in [doc/Export.md](doc/Export.md)): `Write`, untrusted, and `Read`, trusted, which turns numbered entries of names, levels, and terms, and the records, into `kernel.Record`s, checking only the syntax. It imports only `kernel/`. `FuzzExport` reads arbitrary input.
- **`cmd/gpverify/`.** The standalone verifier: it replays an export into a new environment, and reports the first rejection; `-axioms` (its own copy of `elab.Axioms`), `-show` (the kernel's `QualifiedString`), and `-expect ref.gpx`, which compares theorems' statements and all other declarations with a reference. It imports only `kernel/`, `export/`, and `limit/`, which `TestDeps` checks; `tamper_test.go` edits exports, each of which must be rejected at the right declaration.
- **`cmd/goproof/`.** `goproof check` (packages, `dir/...` trees, or files, through `module/` and the cache), `goproof export` (`export.go`: the same check, then the environment's records, prelude included), `goproof fmt`, and `goproof lsp` (`lsp.go`); walks of directories skip `testdata`, as in Go. `check -maxmem` (`memory.go`) and `-timeout` give the kernel and the elaborator an interrupt, a `limit.Guard` (package `limit/`), that fails once the live heap nears the limit or a declaration or directive runs too long (`elab.Config.Begin` restarts its clock); the elaborator then reports one error at the running tactic, directive, or declaration (`elab/interrupt.go`) and stops the package. `check -stats` (`stats.go`) prints time and peak heap per package and the slowest declarations; `bench_test.go` benchmarks cold checks, with the stress package `testdata/stress`. `errorcheck_test.go` checks `examples/testdata/errors/` against its `// ERROR`, `// WARNING`, and `// NOTE` comments, with options on the `// errorcheck` line (`-maxmem=size`, `-timeout=duration`); add a file to its list when its milestone is done.

## Commands

The code is one Go module, `goproof`, with a minimum of Go 1.24 and no dependencies beyond the standard library. Use the standard Go tooling:

```
go build ./...
go test ./...
go test ./kernel -run TestName   # single test
go vet ./...
```

The top-level `Makefile` wraps the common tasks, with the memory and time limits below where they are needed:

```
make              # build ./goproof and ./gpverify
make install      # install it in $(BINDIR), ~/.local/bin by default
make test         # go test ./..., limited
make lint         # gofmt, go vet, goproof fmt -l examples std
make check        # goproof check std/..., examples, tpil, exercises, and euclid, limited
make verify       # export what check checks into .verify/, and run gpverify on it
make golden       # regenerate golden files; review the diff
make asdl         # validate doc/*.asdl (needs pyasdl)
make fuzz         # every fuzz target for FUZZTIME (3m), limited
make bench        # benchmarks of a cold check, into bench.txt
make docs         # SVG figures and PDFs (make -C doc)
make vscode       # package the VS Code extension (needs npm)
```

The abstract syntax of the language is in `doc/grammar.asdl`, and the AST of the package `syntax/` in `doc/ast.asdl`. Keep both in sync with the implementation as it develops, in the same commit as the code change:
- **`doc/ast.asdl`** changes with every change to the AST types in Go.
- **`doc/grammar.asdl`** changes with every change to the syntax, together with the EBNF in the spec.
- **`doc/core.asdl`**, the core language between the elaborator and the kernel, changes with every change to the kernel's terms, `Add` methods, declarations, `TypeChecker` queries, or records.

After changing either, validate it (needs the Python package `pyasdl`):

```
scripts/validate_asdl.py doc/ast.asdl
```

Fuzz only with CPU and memory limits; an unbounded run can exhaust the machine:

```
(ulimit -v 3000000; GOMAXPROCS=2 GOMEMLIMIT=1GiB nice -n 19 go test -run='^$' -fuzz=FuzzKernel -fuzztime=3m -parallel=2 ./kernel/)
```

The same limits apply to `-fuzz=FuzzParse ./syntax/`, `-fuzz=FuzzFormat ./format/`, `-fuzz=FuzzCheck ./elab/`, `-fuzz=FuzzOmega ./elab/`, `-fuzz=FuzzReadd ./kernel/`, `-fuzz=FuzzExport ./export/`, and `-fuzz=FuzzLSP ./lsp/`.

Parser and formatter tests include golden tests over `syntax/testdata/*.gp` and `format/testdata/*.gp`, and the elaborator's tests check `elab/testdata/*.gp`, with the output of directives in `.out` files; regenerate them with `go test ./syntax ./format ./elab -update` and review the diff. The examples must be formatted: `go run ./cmd/goproof fmt -l examples` prints nothing. The examples in `examples/` must check as one package. The negative examples in `examples/testdata/errors/` are checked file by file against their `// ERROR "regexp"` comments, following the Go compiler's test convention (see `examples/testdata/errors/README.md`). The ```go examples of the spec and of `doc/Tutorial.md` are checked and must be formatted (`TestSpecification` in `cmd/goproof`, list `documents`); mark a block with `<!-- fragment -->`, `<!-- errors -->`, or `<!-- continue -->` on the line before it. `make -C doc` builds the PDFs (pandoc and typst) and the SVG figures, drawn by `doc/figures/*.py`; commit the SVGs, not the PDFs. The end-to-end check is `goproof check std/...`, which must pass with no `sorry`; `cmd/goproof`'s `TestExamples` checks `examples/` as one package, `TestExercises` the package `examples/exercises/`, textbook exercises that use only the library, and `TestEuclid` the module `examples/euclid/`, Euclid's propositions in the axioms of System E. Run checks that evaluate (`#eval`, the examples, `std/...`) under `ulimit -v` and a `timeout`, like fuzzing: `goproof check` stops at its memory limit (`-maxmem`, 4GiB by default) and at `-timeout` if given, but tests and fuzzers have no guard. CI (`.github/workflows/ci.yml`) runs `make lint`, `make test`, `make check`, and `make verify` with Go 1.24 and stable, and on pull requests compares `make bench` of the base and the head with `benchstat`, warning of regressions over 20% (`scripts/bench_regressions.sh`). Multi-package tests use modules in `elab/testdata/mods` and `examples/testdata/errors/multi`.
