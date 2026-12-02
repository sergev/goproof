# Goproof Roadmap

## 1. Where things stand

Goproof is a proof assistant in the spirit of Lean 4, with Go syntax. The language is specified in [doc/Language_Specification.md](doc/Language_Specification.md), and the examples in `examples/` check as one package. Milestones M1–M13 are done:

| Area | State |
|---|---|
| Kernel (`kernel/`, ~3.5k lines) | Universe levels, Π, `Prop`, inductive families, generated eliminators, η, proof irrelevance, `Quot`, `Nat` literals with fast arithmetic, K-like reduction, interruption. Fuzzed, with must-reject tests. |
| Frontend (`syntax/`, `format/`, `diag/`) | Scanner with semicolon insertion and look-alike checks, parser, AST in `doc/ast.asdl`, an idempotent formatter, and GCC-style diagnostics. |
| Elaborator (`elab/`, ~17k lines) | Metavariables, unification, implicit and instance arguments, `switch` through case trees, structural, well-founded, and mutual recursion, nested inductive types, equation lemmas, structures with embedding, classes and instances, notation through classes, and list literals. |
| Tactics | `intro`, `exact`, `apply`, `rfl`, `rewrite`, `unfold`, `show`, `revert`, `cases`, `induction`, `calc`, `constructor`, `exists`, `left`, `right`, `exfalso`, `assumption`, `contradiction`, the combinators `{}`, `try`, `for`, and `all`, and the automation `simp`, `decide`, `omega`, and `auto`. |
| Modules (`module/`, `cache/`, `cmd/goproof`) | `goproof.mod`, import cycles, a `.gpo` cache replayed through the kernel, `goproof check` with a memory limit and `-stats`, `goproof fmt`, benchmarks, and CI on GitHub Actions. |
| Library (`std/`, ~3.4k lines) | The prelude (logic, `Nat`, `Int`, classes, decidability, well-founded recursion, the library of automation), plus `logic`, `classical`, `eq`, `list`, and `algebra`. |

A cold check of `std/...` and `examples` takes well under a second.

The main gaps are these:
- **No editor support.** Proof states are only visible through error messages.
- **Runaway reduction that does not allocate.** The memory limit stops a reduction that grows, but one that only runs long, as `#eval ack(4, 2)`, needs an external `timeout`.
- **A thin library.** There are no `Option`, `Fin`, `Subtype`, or order classes, and few list lemmas.
- **Missing everyday tactics**, such as `subst`, `injection`, `specialize`, and `generalize`.
- **Automation with known limits.** `simp` does not rewrite under binders, `omega` is incomplete, and there is no `ring` or `linarith`.

## 2. Principles

These hold for every milestone below:
- **The trust boundary is fixed.** Only `kernel/` is trusted. New features produce core terms that the kernel checks. Tactics never add declarations themselves. Automation proves by reflection or by explicit proof terms, never with new axioms.
- **The kernel stays small**, under about 5k lines. Every addition comes with must-reject tests and fuzzing.
- **The spec comes first.** Language changes go into `doc/Language_Specification.md`, `doc/grammar.asdl`, and `doc/ast.asdl` in the same commit as the code.
- **Go feel.** New syntax reuses Go forms where they fit. Notation stays constrained, not Lean-style extensible syntax.
- **Bounded resources.** Every check, test, and fuzz run must finish in bounded time and memory.

## 3. Short-term milestones

These are ordered by importance. Each one makes the prover more usable on its own.

### M13. Robustness and CI
**Goal:** runaway proofs fail cleanly, and regressions are caught automatically.
- **A memory guard.**
  - The kernel's checker calls an interrupt function, set with `env.SetInterrupt`, every few thousand whnf and defeq steps, and fails the check when it returns an error. Long loops of the elaborator (`simp`, `auto`, unification) call it too.
  - An interruption only makes checks fail, never succeed, so it does not weaken trust.
  - `goproof check -maxmem`, with a generous default, sets a soft limit with `debug.SetMemoryLimit` and an interrupt that fails when the heap exceeds the limit, reporting which declaration, tactic, or directive was running.
  - `#eval`, `#reduce`, `decide`, the ground evaluation of `simp`, and `omega`'s `Check` are all covered.
- **CI with GitHub Actions**, under `ulimit`:
  - `go vet`, the formatting check (`goproof fmt -l`), and `go test ./...`;
  - `goproof check std/...` and the examples;
  - the errorcheck tests;
- **Benchmarks.** Time and peak memory of checking `std/...`, the examples, and a stress package of deep recursion and large `decide` and `omega` goals. CI reports regressions beyond a threshold.

**Done when** a pathological `#eval` fails with a diagnostic within the default memory limit, without an external limit, and CI is green on `main`.

### M14. Everyday tactics and diagnostics
**Goal:** the common proof steps are one tactic each, and failures say why.
- **New tactics** (spec §7.4–7.5):
  - `subst h`;
  - `injection h`;
  - `specialize h(a, b)`;
  - `generalize e == x`;
  - `clear h`;
  - `rename` (syntax to be settled in the spec);
  - `funext x`, which uses `Funext` and depends on `Quot.Sound`;
  - `cases h at`-style destructuring of a hypothesis in place;
  - `induction x using r` with a custom eliminator.
- **`at` everywhere.** `simp`, `rewrite`, and `unfold` already take `at h`. Extend this to several locations (`at h1, h2`) and to all hypotheses (`at *`).
- **Diagnostics:**
  - **Tactic failures** show the goal they ran on.
  - **Type mismatches** show the expected and actual types, unfolded only as far as they differ.
  - **Unsolved metavariables** name their origin, such as "the implicit argument A of f".
  - **Misspelled names** get "did you mean" suggestions.
  - **`auto`, `simp`, and `omega`** print what they tried, with `-v`.
- **`#goals` / `trace`**, a tactic that prints the proof state, for use until M16 exists.
- Every new tactic error gets a test in `examples/testdata/errors/`.

**Done when** the examples need no workaround that a listed tactic would replace, and every tactic failure in `elab/testdata` prints its goal.

### M15. Standard library, first growth
**Goal:** a newcomer can prove textbook facts about numbers, lists, and options without first writing basic lemmas.
- **Data types:**
  - `Option`, `Sum`, `Subtype`, and `Fin` (with `Fin n` index notation);
  - `Bool` with its lemmas;
  - `Prod` and `Sigma` lemmas;
  - `Char` and `String` basics.
- **Order:**
  - the classes `Preorder`, `PartialOrder`, and `LinearOrder`, with instances for `Nat`, `Int`, and `Bool`;
  - `min` and `max`;
  - `Trans` instances for `calc`.
- **Arithmetic:**
  - divisibility `Dvd` (`a | b`), `gcd` and `lcm`, moved and generalized from `examples/gcd.gp`;
  - primes, with the infinitude of primes;
  - `Nat.pow` lemmas.
- **Lists:**
  - `length`, `append`, `map`, `filter`, `reverse`, `foldr`, and `foldl` lemmas;
  - membership, `get` and index lemmas, `Sorted`, `Perm`, `take`, `drop`, `zip`, and `All`/`Any`.
- **Sets as predicates.** `Set[A]`, with `Mem`, subset, union, and intersection, and set-builder notation through function literals.
- **Deriving.**
  - `type T inductive { … } deriving(DecidableEq, Inhabited)`, a spec change.
  - Instances are generated by the elaborator, as definitions the kernel checks.
  - It makes `decide` work on user types.
- **`@simp` tags** on the new lemmas, so that `simp` closes the routine goals.
- **A library guide** (`std/README.md`): naming conventions (`AddComm`, `LengthAppend`), where lemmas go, and which axioms each package may use.

**Done when** a set of about 30 textbook exercises (`examples/exercises/`) checks with short proofs.

### M16. Language server and VS Code
**Goal:** see the proof state as you write the proof.
- **`goproof lsp`**, a language server over stdio, using only the standard library (JSON-RPC by hand), with:
  - **diagnostics** on change;
  - **the proof state** before and after the tactic at the cursor, recorded by the elaborator by source span;
  - **hover**, showing the type and documentation of a name, and the type of a subterm;
  - **go to definition**, including into `std/` and the prelude;
  - **formatting**, through `format/`;
  - **completion** of names, fields, and methods.
- **Incremental checking.** A file's declarations are re-elaborated from the first change on, with the environment truncated by `env.Truncate`, and imported packages come from the cache.
- **A VS Code extension** (`editors/vscode/`), with syntax highlighting (a TextMate grammar), the LSP client, and a goal panel. Other editors use the server directly.

**Done when** editing `examples/` in VS Code shows goals at the cursor, with a response under 200 ms after each keystroke on files of the size of `std/prelude/nat_order.gp`.

### M17. Stronger automation
**Goal:** the routine algebra and arithmetic of the library is automatic.
- **`simp`:**
  - rewriting under binders, through `Funext` (depends on `Quot.Sound`) for terms and through `forall`/`exists` congruence for propositions;
  - `simp [*]`, which uses all hypotheses;
  - `simp?`, which prints the `simp only` call that would suffice;
  - arithmetic normalization of linear terms, reusing the normal form of `omega`.
- **`ring`**, which normalizes commutative (semi)ring expressions by reflection, as `omega` does:
  - a polynomial normal form in the prelude, with `Check` and `CheckSound`;
  - it works for `Nat`, `Int`, and the `std/algebra` instances;
  - the class it needs moves into the prelude.
- **`omega`:** dark and grey shadows, or the Omega test proper, so that it is complete for linear integer arithmetic. Hypotheses under `exists` and `forall` are out of scope.
- **`linarith`**, which proves linear goals over ordered fields once `Rat` exists (long term). Until then, the infrastructure is shared with `omega`.
- **`auto`:**
  - configurable depth (`auto(depth: 8)`);
  - hint sets through an attribute `@auto`;
  - `simp` as a step;
  - a cache of failed goals, to cut repeated search.

**Done when** the `std/algebra` and M15 lemmas need no manual arithmetic steps that `ring` or `omega` would prove.

### M18. Proof export and a standalone verifier
**Goal:** a proof can be checked again by a small program that trusts only the kernel. The elaborator's queries to the kernel (`Infer`, `WHNF`, `IsDefEq`) need no trust. Only the `Add` calls do, and they already flow one way as records, so the records of a package are a complete certificate of it.
- **Records for the built-ins.** `InitNat`, `InitString`, and `AddQuot` become record kinds, so that a stream of records rebuilds the whole environment, prelude included. `Replay` checks them as their methods do, including what `AddQuot` requires of `Eq`.
- **An export format**, described in `doc/Export.md`, with its records in `doc/core.asdl`:
  - a text file with a version header, then numbered names, levels, and terms, shared as in `.gpo` files, then the records in order;
  - all the packages a target needs, in import order, with the prelude first;
  - nothing from the elaborator: no views, namespaces, instances, or output of directives.
- **`goproof export`**, which writes the file for packages or `dir/...`, from the cache when it is up to date.
- **A reader package `export/`**, which imports only `kernel/`. It is trusted, so it stays small and has its own fuzz target, `FuzzExport`.
- **`gpverify`** (`cmd/gpverify`), which imports only `kernel/` and `export/`:
  - It replays every record and reports the first rejection by declaration name.
  - It lists the axioms that the named declarations depend on, including `sorry`.
  - `-show name` prints a declaration's type in a minimal core syntax of the verifier's own, not with `elab/print.go`, so that what was proved can be read without trusting the elaborator.
  - `-expect file` compares the types of the named declarations with those in a reference export.
- **`goproof check` is unchanged.** It still checks each declaration as it is elaborated, with source positions. The verifier gives extra assurance, for CI and for proofs shipped without their sources.
- **CI** exports `std/...` and the examples and runs `gpverify` on them.
- **Tests:**
  - Round trip: a package that `goproof check` accepts is accepted by `gpverify` after export.
  - Tampered exports, which the verifier must reject: a changed proof term, records out of order, a name declared twice, a built-in record in the wrong place, and an entry for a generated constant such as `T.Rec`, which a record cannot supply.
  - A test of `go list -deps ./cmd/gpverify`, which must not include `syntax/`, `elab/`, `cache/`, or `module/`.

**Done when** `gpverify` accepts the exports of `std/...` and the examples, rejects every tampered export in its tests, depends only on `kernel/` and `export/`, and lists for each package of `std/` the same axioms that `std/std_test.go` finds.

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
  - `field` once `Rat` and `Real` exist;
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
- **`Quot`-based types** in the library: `Multiset`, `Rat`, `Finset`.

**Library**
- `Rat`, `Real` (Cauchy sequences over a quotient), and `Complex`.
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
- **Resource exhaustion.** Kernel reduction is unbounded by nature. `goproof check` stops at its memory limit (M13), but not a reduction that runs long without allocating, so tests and scripts still run checks under `timeout`, and `ulimit` where they bypass the limit, as the fuzzers do.
- **The prelude's growth.** Tactics need their library in the prelude, so the prelude grows with automation (`omega`, then `ring`). Keep it to what tactics need, and put everything else in `std/<name>`.
- **Responsiveness of the editor** depends on incremental checking. If whole-file re-elaboration is too slow, M16 needs the per-declaration cache from the long-term list.
- **The library's size versus a single maintainer.** Breadth comes only from conventions and automation that make each lemma cheap. M15 and M17 should land before a large library push.

## 6. Testing

- **Unit and golden tests.**
  - Every package has `go test` unit tests.
  - The parser, formatter, and elaborator have golden tests (`testdata/*.gp`, with `.out` files).
  - Kernel tests include cases it must reject.
- **End to end.** `goproof check std/...` passes with no `sorry` and only the allowed axioms. `examples/` checks as one package and is formatted. The files in `examples/testdata/errors/` fail with their `// ERROR` messages.
- **Fuzzing.** The fuzz targets are `FuzzKernel`, `FuzzParse`, `FuzzFormat`, and `FuzzCheck`, always run with CPU and memory limits.
- **Every milestone adds its own tests:** errorcheck files for new diagnostics, and examples for new features.
