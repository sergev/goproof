# Goproof Roadmap

## 1. Where things stand

Goproof is a proof assistant in the spirit of Lean 4, with Go syntax. The language is specified in [doc/Language_Specification.md](doc/Language_Specification.md), and the examples in `examples/` check as one package. Milestones M1–M18 are done:

| Area | State |
|---|---|
| Kernel (`kernel/`, ~3.7k lines) | Universe levels, Π, `Prop`, inductive families, generated eliminators, η, proof irrelevance, `Quot`, `Nat` literals with fast arithmetic, K-like reduction, interruption, `Readd` of the declarations of a previous check, and records of every declaration, built-ins included, that rebuild the environment. Fuzzed, with must-reject tests. |
| Frontend (`syntax/`, `format/`, `diag/`) | Scanner with semicolon insertion and look-alike checks, parser, AST in `doc/ast.asdl`, an idempotent formatter, and GCC-style diagnostics. |
| Elaborator (`elab/`, ~22k lines) | Metavariables, unification, implicit and instance arguments, `switch` through case trees, structural, well-founded, and mutual recursion, nested inductive types, equation lemmas, structures with embedding, classes and instances, notation through classes, list literals, and `@derive`. |
| Tactics | `intro`, `exact`, `apply`, `rfl`, `rewrite`, `unfold`, `show`, `revert`, `clear`, `rename`, `specialize`, `generalize`, `subst`, `injection`, `funext`, `cases`, `if`, `induction` (also `using` an eliminator), `calc`, `constructor`, `exists`, `left`, `right`, `exfalso`, `assumption`, `contradiction`, `trace`, the combinators `{}`, `try`, `for`, and `all`, and the automation `simp` (also under binders, with `simp *`, `simp?`, and a normal form of sums), `decide`, `omega` (complete, by the Omega test), `ring`, `linarith`, and `auto` (with a depth, `@auto` hints, and a failure cache); locations `at h, \|-` and `at *`. Errors show the goals, where types differ, the origin of what cannot be inferred, and suggestions for misspelled names; `-v` shows what automation tried. |
| Modules (`module/`, `cache/`, `cmd/goproof`) | `goproof.mod`, import cycles, a `.gpo` cache replayed through the kernel, `goproof check` with memory and time limits and `-stats`, `goproof fmt`, benchmarks, and CI on GitHub Actions. |
| Export (`export/`, `cmd/gpverify`) | `goproof export` writes the kernel's records of packages and their imports as text; `gpverify`, with only the kernel and the reader, checks them again, lists axioms, prints statements, and compares them with a reference. CI verifies the exports of `std/...` and the examples. |
| Editor (`lsp/`, `vscode/`) | `goproof lsp`, a language server: diagnostics as you type, the goals at the cursor, hover, go to definition, completion, and formatting, with incremental checking that answers in tens of milliseconds. A VS Code extension with a goal panel. |
| Library (`std/`, ~8.5k lines) | The prelude (logic, `Nat`, `Int`, classes, decidability, well-founded recursion, the commutative (semi)rings and ordered fields of `ring` and `linarith`, the library of automation), plus `logic`, `classical`, `eq`, `list`, `algebra`, `option`, `sum`, `subtype`, `fin`, `bool`, `prod`, `strings`, `order`, `nat`, `rat`, and `set`, with a guide in `std/README.md` and about 60 exercises in `examples/exercises/`. |

A cold check of `std/...` or of `examples` takes about three seconds; in the editor, a check after an edit takes tens of milliseconds.

The main gaps are these:
- **A first library.** Lists, numbers, rationals, orders, and sets have their basic laws, but there are no reals, finite sets, or big operators.
- **Automation within its theories.** `simp`, `omega`, `ring`, `linarith`, and `auto` cover rewriting and linear and polynomial arithmetic; there is no `field`, `positivity`, or congruence closure (§4).

## 2. Principles

These hold for every milestone below:
- **The trust boundary is fixed.** Only `kernel/` is trusted. New features produce core terms that the kernel checks. Tactics never add declarations themselves. Automation proves by reflection or by explicit proof terms, never with new axioms.
- **The kernel stays small**, under about 5k lines. Every addition comes with must-reject tests and fuzzing.
- **The spec comes first.** Language changes go into `doc/Language_Specification.md`, `doc/grammar.asdl`, and `doc/ast.asdl` in the same commit as the code.
- **Go feel.** New syntax reuses Go forms where they fit. Notation stays constrained, not Lean-style extensible syntax.
- **Bounded resources.** Every check, test, and fuzz run must finish in bounded time and memory.

## 3. Short-term milestones

These are ordered by importance. Each one makes the prover more usable on its own.

### M18. Proof export and a standalone verifier
**Goal:** a proof can be checked again by a small program that trusts only the kernel. The elaborator's queries to the kernel (`Infer`, `WHNF`, `IsDefEq`) need no trust. Only the `Add` calls do, and they already flow one way as records, so the records of a package are a complete certificate of it.
- **Records for the built-ins.** `InitNat`, `InitString`, and `AddQuot` become record kinds, so that a stream of records rebuilds the whole environment, prelude included. `Replay` checks them as their methods do, including what `AddQuot` requires of `Eq`.
- **An export format**, described in `doc/Export.md`, with its records in `doc/core.asdl`:
  - a text file with a version header, then numbered names, levels, and terms, shared as in `.gpo` files, and the records in order, each after the entries it uses;
  - all the packages a target needs, in import order, with the prelude first;
  - nothing from the elaborator: no views, namespaces, instances, or output of directives.
- **`goproof export`**, which writes the file for packages or `dir/...`, from the cache when it is up to date.
- **A reader package `export/`**, which imports only `kernel/`. It is trusted, so it stays small and has its own fuzz target, `FuzzExport`.
- **`gpverify`** (`cmd/gpverify`), which imports only `kernel/`, `export/`, and `limit/`, whose guard can only make a check fail:
  - It replays every record and reports the first rejection by declaration name.
  - It lists the axioms that the named declarations depend on, including `sorry`.
  - `-show name` prints a declaration's type in the kernel's core notation, not with `elab/print.go`, so that what was proved can be read without trusting the elaborator.
  - `-expect file` compares the file with a reference export: the statements of its theorems, and its other declarations exactly, since the export's own definitions give the statements their meaning.
- **`goproof check` is unchanged.** It still checks each declaration as it is elaborated, with source positions. The verifier gives extra assurance, for CI and for proofs shipped without their sources.
- **CI** exports `std/...` and the examples and runs `gpverify` on them.
- **Tests:**
  - Round trip: a package that `goproof check` accepts is accepted by `gpverify` after export.
  - Tampered exports, which the verifier must reject: a changed proof term, records out of order, a name declared twice, a built-in record in the wrong place, and an entry for a generated constant such as `T.Rec`, which a record cannot supply.
  - A test of `go list -deps ./cmd/gpverify`, which must not include `syntax/`, `elab/`, `cache/`, or `module/`.

**Done when** `gpverify` accepts the exports of `std/...` and the examples, rejects every tampered export in its tests, depends only on `kernel/`, `export/`, and `limit/`, and lists for each package of `std/` the same axioms that `std/std_test.go` finds.

## 4. Long-term improvements (nice to have)

These have no fixed order, and are picked up when they serve a concrete need.

**Trust and independent checking**
- **A second kernel** for M18's export format, written independently of `kernel/`, possibly in another language, and checked in CI against `std/...`.
- **Differential fuzzing** of the kernel against the second kernel.
- **A report of a proof's trusted base:** besides M18's axioms, the size of its terms.

**Performance and scale**
- **Parallel checking**, of independent packages and of independent declarations within a package. The order of `order.go` already gives the dependency graph.
- **Kernel sharing:** hash-consing of terms, and a defeq cache that persists across declarations. The caches already hold every term that `whnf` passes through, in two generations, so that the values `BRecOn` shares are reduced once; and well-founded recursion unfolds the lazy accessibility proofs of `WfGen`.
- **Smaller proof terms:** sharing of common subterms in `.gpo` files, and abstraction of repeated subproofs.
- **A per-declaration cache**, so that editing one theorem re-checks only it and its dependents.
- **Profiling output:** time per declaration and per tactic, with `goproof check -profile`.

**Automation**
- **Library search.** `exact?` and `apply?` over an index of the environment, a discrimination tree keyed by conclusions.
- **Other tactics:**
  - congruence closure (`cc`);
  - `norm_num` for numeric literals beyond `Nat`;
  - `field`, now that `Rat` exists;
  - `positivity`;
  - `conv` blocks, to rewrite at a chosen position.
- **A rule-based search in the style of Aesop**, with user rule sets.
- **A hammer.** An external SMT or ATP solver finds the facts a proof needs, and the proof is rebuilt by `auto` or `simp`. The solver stays untrusted.

**Language**
- **Constrained user notation.** Infix operators bound to functions with a declared precedence, using the Unicode symbols that §4.6 keeps free (`∈`, `⊆`, `∘`, `×`), and postfix notation with modifier letters (`Aᵀ`).
- **User tactics.** `tactic` declarations that compose existing tactics with parameters, as macros. They are not a meta-programming language.
- **Fewer limits on nested inductive types:** nested occurrences under binders and in indices.
- **Coinductive types**, or a documented encoding of them.
- **Structure updates** (`p{x: 1, ..q}` in Go style), and pattern matching on structures in `intro` and `have`.
- **`Quot`-based types** in the library: `Multiset`, `Finset`.

**Library**
- `Real` (Cauchy sequences over a quotient), and `Complex`.
- Finite sets and big operators (`Sum`, `Prod` over `Finset`).
- Algebra: groups, rings, fields, modules, ideals, and order structures.
- Number theory and combinatorics, as worked examples.
- A contribution guide and a review checklist, toward a Mathlib-style library.

**Tooling**
- **`goproof doc`**, which writes HTML or Markdown documentation of a package's declarations, with their doc comments.
- **`goproof vet`**, a linter. It reports unused hypotheses and imports, `@simp` lemmas that loop or never fire, and names that break the conventions.
- **A REPL** (`goproof repl`) for `#eval`, `#check`, and tactics.
- **A web playground.** A WebAssembly build (`GOOS=js`) of the checker, with an editor and the goal view.
- **Versioned dependencies.** `goproof.mod` requires other modules by version, fetched as Go modules are.
- **A migration tool** that renames lemmas across a module after library changes.

## 5. Risks

- **Kernel correctness.** Every addition to `kernel/` is the riskiest change in the project. Keep it rare, small, fuzzed, and paired with must-reject tests. The second checker is the long-term answer.
- **Resource exhaustion.** Kernel reduction is unbounded by nature. `goproof check` stops at its memory limit (M13), and at a time limit per declaration with `-timeout` (M16), but tests and fuzzers bypass them, so they still run under `timeout` and `ulimit`.
- **The prelude's growth.** Tactics need their library in the prelude, so the prelude grows with automation (`omega`, then `ring`). Keep it to what tactics need, and put everything else in `std/<name>`.
- **Responsiveness of the editor** depends on incremental checking, which reuses the declarations before the first change in the elaborator's order. An edit early in a large package checks the rest again; the goals at the cursor come first, but the diagnostics wait. If that becomes too slow, the per-declaration cache of the long-term list is the answer.
- **The library's size versus a single maintainer.** Breadth comes only from conventions and automation that make each lemma cheap. M15 and M17 made routine lemmas cheap; keep it so before a large library push.

## 6. Testing

- **Unit and golden tests.**
  - Every package has `go test` unit tests.
  - The parser, formatter, and elaborator have golden tests (`testdata/*.gp`, with `.out` files).
  - Kernel tests include cases it must reject.
- **End to end.** `goproof check std/...` passes with no `sorry` and only the allowed axioms. `examples/` checks as one package and is formatted. The files in `examples/testdata/errors/` fail with their `// ERROR` messages.
- **Fuzzing.** The fuzz targets are `FuzzKernel`, `FuzzParse`, `FuzzFormat`, `FuzzCheck`, `FuzzReadd`, and `FuzzLSP`, always run with CPU and memory limits.
- **Every milestone adds its own tests:** errorcheck files for new diagnostics, and examples for new features.
