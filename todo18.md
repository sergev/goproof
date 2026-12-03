# M18: Proof export and a standalone verifier — tasks

M18 lets a proof be checked again by a small program that trusts only the kernel:

```
$ goproof export -o std.gpx std/...
$ gpverify std.gpx
std.gpx: ok, N records
$ gpverify -axioms std.gpx '"std/classical".Em'
"std/classical".Em: "std/classical".Choice "std/logic".Propext "std/prelude".Quot.Sound
$ gpverify -show std.gpx '"std/nat".GcdComm'
theorem "std/nat".GcdComm : (m : "std/prelude".Nat) → (n : "std/prelude".Nat) → …
```

The elaborator's queries to the kernel (`Infer`, `WHNF`, `IsDefEq`) need no trust; only the `Add` calls do, and they already flow one way, as records. So the records of a package and its imports are a complete certificate of it.

Design decisions, in `doc/Export.md` and the spec since T1:
- **Built-in records.**
  - `InitNat`, `InitString`, and `AddQuot` become record kinds: `RecInitNat`, `RecInitString`, and `RecQuot`.
  - `InitNat` records one `RecInitNat`, not the inductive types and definitions it adds inside.
  - `Replay` of these records calls the methods, so it checks what they check. `RecInitString` checks the prelude's `List`, `Char`, and `String`, and `RecQuot` checks `Eq`.
  - So a stream of records rebuilds the whole environment, prelude included, and the first record must be `RecInitNat`.
  - `Truncate` never goes below a built-in record: the language server truncates only to the end of the imports, which come after the prelude.
- **The export format** (`.gpx`) is text, one entry per line, in the spirit of Lean 4's `lean4export`:
  - The header is `goproof-export 1`.
  - Then come numbered entries: names (a package path and parts), levels, and terms. An entry refers to others only by smaller numbers, so terms are shared and the file is read in one pass.
  - Then come the records, in the order the environment added them.
  - Strings are quoted as in Go (`strconv.Quote`), and natural numbers are written in decimal.
  - It holds all the packages a target needs, in import order, with the prelude first. It holds nothing from the elaborator: no views, namespaces, instances, `@simp` sets, or directive output.
  - The writer and the reader are both in `export/`. Only the reader is trusted, and the writer is small.
- **The package `export/`** imports only `kernel/`.
  - It builds terms with the kernel's exported constructors only; the format has no free variables or metavariables.
  - It rejects malformed input with a line number: references out of range or forward, unknown kinds, bad names or numbers, and trailing garbage.
  - Whether the records are well-typed is the kernel's business, when they are replayed.
- **`goproof export [-o file] packages`** checks as `goproof check` does, from the `.gpo` cache when it is up to date, and writes `env.Records()`, which is already in import order.
  - It refuses to write if any package has errors or was interrupted.
  - A `sorry` is exported, as the prelude's axiom `SorryAx`, with the usual warning; the verifier lists it.
- **`gpverify [flags] file [names]`** (`cmd/gpverify`):
  - It replays every record into a new environment and reports the first rejection with the declaration's name and the kernel's message. It prints a summary line.
  - `-axioms` lists the axioms that each named declaration depends on, through types and values, as `elab.Axioms` does. It has its own copy of that walk, of about 40 lines, since it may not import `elab`.
  - `-show` prints each named declaration's kind, name, level parameters, and type. It uses the kernel's core notation of spec §8.1, `Expr.String`, with names qualified by their package, so that what was proved can be read without trusting the elaborator's printer.
  - `-expect ref.gpx` checks that every theorem and axiom in the reference export is a declaration of the same name and kind, with the same type and level parameters up to binder names. The use case: a reference made from a file of statements with `sorry` proofs, against the export of the real proofs. Then `gpverify -expect` shows that the real proofs prove those statements, with no axiom beyond those listed.
  - `-maxmem` and `-timeout`, as in `goproof check`, through `limit/`.
  - It imports only `kernel/`, `export/`, and `limit/`. `limit/` can only make a check fail, so it adds nothing to trust; the Roadmap's "only `kernel/` and `export/`" is amended so.
- **`goproof check` is unchanged.** The verifier is extra assurance, for CI and for proofs shipped without their sources.

Do the tasks in order. Each one ends with something tested.

## T1. Design

- Write `doc/Export.md`:
  - the format, with a grammar of its lines and an example: the export of a two-line package, after the prelude;
  - the commands `goproof export` and `gpverify`, their flags, and their exit codes;
  - what the verifier trusts (the kernel, `export/`'s reader, and the reference of `-expect`), and what it does not (the elaborator, the cache, `goproof export`).
- Update `doc/core.asdl`, `doc/Kernel.md` (§ on records), and spec §8.2 and §8.8 for the built-in records.
- Add `goproof export` to the spec's description of the command (§6.1).
- Add `.gpx` to `doc/Terminology.md`.
- Amend the Roadmap's dependency rule to allow `limit/`.
- **Test:** `make asdl`; `TestSpecification` still passes.

## T2. Built-in records in the kernel

- Add `RecInitNat`, `RecInitString`, and `RecQuot` to `record.go`.
  - `InitNat`, `InitString`, and `AddQuot` record themselves, and only themselves.
  - `Replay` calls them.
  - `recordEqual` compares kinds.
  - `Truncate` panics below a built-in record; that would be a bug of the caller.
- `cache/` never stores them, because a package's records come after the prelude's. Its encoder rejects them, and its tests say so.
- **Must-reject tests:**
  - `RecInitString` before `List` is declared, or with a `List` of the wrong type;
  - `RecQuot` before `Eq`, or twice;
  - `RecInitNat` twice, or after another record;
  - an `AddDefinition` of `"std/prelude".Nat.Add` after `RecInitNat`.
- **Test:** replaying the records of `LoadPrelude` into a new environment gives the same declarations, and literals and `Quot` reduce there. `FuzzReadd` and `FuzzKernel` still pass, with the new kinds among their inputs.
- Keep the kernel's growth under 100 lines.

## T3. The package `export/`

- `export.Write(w io.Writer, records []kernel.Record) error` writes the format of T1. It shares names, levels, and terms by pointer and by structure, so the output does not depend on how the terms were shared in memory.
- `export.Read(r io.Reader) ([]kernel.Record, error)` reads a file in one pass and does nothing else.
  - Nothing reaches the kernel but records.
  - Bound-variable indices, projection indices, and binder infos are checked to be in range.
  - Its errors give the line number.
- **Tests:**
  - A round trip, `Read(Write(rs))` equal to `rs` by `recordEqual`, over the records of `std/...` and the examples. Report the file size and the time of each step; if the export of `std/...` passes about 50 MB, share more before going on.
  - Malformed inputs, one test each.
  - `go list -deps ./export` contains no module package but `kernel`.
- `FuzzExport` (`export/fuzz_test.go`): `Read` never panics, and what it reads writes back to an equal record list. The seeds are small exports and their mutations. It runs under the limits of CLAUDE.md.

## T4. `goproof export`

- In `cmd/goproof/export.go`, share the loading and checking of `check.go`, factored as needed, with the cache, `-maxmem`, and `-timeout`.
  - It writes to `-o file`, or to standard output.
  - It takes packages, `dir/...`, and files, as `check` does.
- It exits with status 1, with no output file, if any package has errors or was interrupted.
- **Tests (`export_test.go`):**
  - The export of a small module in `testdata` reads back to records that replay into a new environment.
  - A package with a `sorry` exports, with the warning.
  - A package with an error writes nothing.
  - Exports from the cache and from elaboration are the same, byte for byte.

## T5. `gpverify`

- In `cmd/gpverify`, read the file and replay its records into `kernel.NewEnv()`, with an interrupt from `limit/`.
  - On success, print the summary; on a rejection, print the declaration and the kernel's message, and exit with status 1. A read error exits with status 2.
- Add `-axioms`, `-show`, and `-expect` as in the design.
  - Names are written as the kernel prints them, `"pkg".A.B`.
  - An unknown name is an error.
- The kernel's printer gets an option for qualified names, if T1 found it needs one. It stays a printer, and does nothing else.
- **Tests (`cmd/gpverify/main_test.go`):**
  - The exports of `std/...` and the examples verify.
  - For each package of `std/`, `-axioms` over its declarations gives the axioms that `std/std_test.go` allows, and no others.
  - `-show` of a few theorems, as golden output.
  - `-expect` against a statements file with `sorry`, accepted. A changed statement is rejected, and so is a missing theorem.
  - `go list -deps ./cmd/gpverify` contains no module package but `kernel`, `export`, and `limit`: no `syntax`, `elab`, `cache`, `module`, `diag`, or `std`.

## T6. Tampered exports

Each of these is a test in `cmd/gpverify`, on the export of a small package, edited as text or as records. Each must be rejected, with the right declaration named:
- a changed proof term, as one `Eq.Refl` changed to another theorem's proof;
- a changed statement, with its proof unchanged;
- records out of order, with a use before its declaration;
- a name declared twice;
- a built-in record moved or dropped: `RecQuot` before `Eq`, or no `RecInitNat`;
- a record for a generated constant, such as a definition named `T.Rec` or `T.Mk`, which the kernel declares itself;
- an axiom added, which the export accepts and `-axioms` lists;
- an inductive type made non-positive;
- a universe level changed so that it becomes inconsistent.

Add the files that are not covered by the in-memory tests as seeds of `FuzzExport`.

## T7. CI and the Makefile

- Add `make verify`, which exports `std/...`, the examples, and the exercises, and runs `gpverify` on them under the limits of `make check`.
- Make it part of `make check`, if the time allows, or add a CI step of its own.
- Add `gpverify` to `make build` and `make install`.
- `make fuzz` runs `FuzzExport`.
- **Test:** CI passes on a branch. Report the time of `make verify`.

## T8. Review

- Update `CLAUDE.md`:
  - the architecture, with `export/`, `cmd/gpverify`, and the built-in records in the kernel's section;
  - the commands;
  - the fuzz targets.
- Update `doc/Kernel.md`, `doc/Export.md` against the code, the README, the Tutorial (a short section on shipping a proof), and `Roadmap.md` §1.
- Run every fuzz target for 3 minutes, under the limits.
- Check the done criterion of the Roadmap:
  - `gpverify` accepts the exports of `std/...` and the examples;
  - it rejects every tampered export in its tests;
  - it depends only on `kernel/`, `export/`, and `limit/`;
  - it lists, for each package of `std/`, the axioms that `std/std_test.go` finds.
