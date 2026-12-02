# M16: Language server and VS Code — tasks

M16 shows the proof state as you write the proof. With the cursor on `omega`, the goal panel beside the editor shows:

```
▸ before omega
n m : Nat
h : n < m
⊢ n + 1 <= m

▸ after omega
no goals
```

Hovering over a name shows its type and doc comment. Go to definition jumps into the package, its imports, or `std/` and the prelude. Errors appear as you type.

Design decisions, to be confirmed in T1:
- **The server** is a package `lsp/` and the command `goproof lsp`. It talks LSP 3.17 over stdio and uses only the standard library: framing by `Content-Length` and JSON-RPC 2.0 by hand, messages with `encoding/json`. It implements only what the editor features below need. Documents are synced in full, since files are small.
- **Positions.** The checker counts bytes; LSP counts UTF-16 code units by default. The server offers `utf-8` when the client accepts it (`general.positionEncodings`), and converts per line otherwise. Diagnostics have a position, not a range, so the range is the token at the position.
- **Unsaved buffers.** `module.Loader` takes an overlay of open documents by path, so the edited package and the packages that import it see the buffers.
- **What is checked.** On a change, the server checks the package of the edited file on top of its imports. The imports are checked once per session, from the `.gpo` cache when it is up to date, and kept in memory. A package is checked again when one of its files changes, on disk or in a buffer, and then so are the packages that import it. The edited package is elaborated after `env.Truncate` to the imports' records.
- **Incremental checking within a package.** Elaboration runs in the groups of `order.go`, not in source order. Each group gets a key: a hash of its declarations' source, the keys of the groups it refers to, and the imports' keys. The server keeps the elaborator's state and the record count after each group. On a change, it keeps the longest prefix of the order whose keys are unchanged, truncates the environment after it, and elaborates the rest. If a whole-package re-check from the first changed group is fast enough on files of the size of `std/prelude/nat_order.gp` (T5 measures it), the per-declaration cache of the long-term list stays there.
- **Cancellation and limits.** A new edit cancels the check in progress through the interrupt that `-maxmem` already uses (`Config.Interrupt`, `env.SetInterrupt`). The same interrupt enforces a memory limit and a per-declaration time limit, reported at the running tactic. A long reduction then never blocks the editor. Results are published group by group, so the declaration at the cursor shows its result before the rest of the file is done.
- **Proof state.** With `Config.Info` set, the elaborator records:
  - each tactic's span, with the goals before and after it, printed when recorded, since later tactics assign them;
  - each name's span and its object;
  - each elaborated subterm's span and type.

  With `Info` nil, nothing is recorded and nothing is printed. The goals at a position are those of the innermost tactic that contains it, or after the tactic that ends before it. The server answers a custom request `goproof/goals`.
- **Definitions in `std/`.** The standard library is embedded, so the server writes it once to the user cache directory (`<cache>/std/<hash>/`, read-only), and its locations point there. Views gain the positions of their objects, so that definitions in cached imports are found.
- **The VS Code extension** (`editors/vscode/`) is plain JavaScript, with no build step, and one dependency, `vscode-languageclient`, installed with npm. It has:
  - a TextMate grammar and a language configuration;
  - the client, which starts `goproof lsp`;
  - the goal panel, a webview that asks for `goproof/goals` when the cursor moves.

  npm is needed only to build the extension, not to build or test the checker. `make vscode` installs the dependency and packages a `.vsix` with `vsce`. Other editors use the server directly.

Do the tasks in order. Each one ends with something tested.

## T1. Design document
- [ ] `doc/Editor.md`: the server's capabilities, the request `goproof/goals` and its result, position encoding, unsaved buffers, what is checked on a change and what is kept, cancellation and limits, and where `std/` is written. Add it to `doc/Makefile`.
- [ ] Roadmap.md: the decisions above, where they change M16. CLAUDE.md: `lsp/` in the architecture, once T2 lands.
- Done when: the document is written and reviewed against the code it describes: `module.Loader`, `elab.Config`, `kernel.Env.Truncate`, and the interrupt in `cmd/goproof/memory.go`.

## T2. Protocol
- [ ] `lsp/`: reading and writing framed messages, JSON-RPC requests, responses, notifications, errors, and `$/cancelRequest`; a dispatcher by method; `initialize` with the capabilities, `initialized`, `shutdown`, and `exit`.
- [ ] A document store: `didOpen`, `didChange` (full), `didClose`, `didSave`, with versions. Conversion between byte offsets and LSP positions in both encodings, tested on non-ASCII lines and on astral-plane characters.
- [ ] `goproof lsp` in `cmd/goproof`, with `-maxmem` and a log file option (`-log`), since stdout carries the protocol.
- [ ] Tests over in-memory pipes: a scripted session from `initialize` to `exit`, malformed headers and bodies, unknown methods, and requests after `shutdown`. A fuzz target `FuzzLSP` on the reader and the dispatcher.
- Done when: a session opens and closes documents and shuts down cleanly. Malformed input gets an error response or is dropped, and never panics.

## T3. Diagnostics
- [ ] An overlay in `module.Loader`: the contents of open documents replace the files on disk. Test it in `module/`.
- [ ] On open and change, after a short debounce: find the module and the package of the document, check its imports (kept in memory, from the cache), check the package, and publish the diagnostics of each of its files. Notes become `relatedInformation`; warnings and errors keep their severity. Files whose diagnostics went away get an empty list.
- [ ] Cancellation: a new change interrupts the check in progress. Limits: the memory guard of `check -maxmem` and a per-declaration time limit, both reported as diagnostics at the running declaration.
- [ ] Changes to imported packages: on save, or on a change to an open document of another package, the packages that import it are checked again.
- [ ] Tests: diagnostics after open, after an edit that fixes the error, after an edit in an imported package, and for a reduction that runs past the time limit, as `#eval ack(4, 2)`.
- Done when: the errors of `examples/testdata/errors/*.gp`, opened in the server, are those that `errorcheck_test.go` expects, at the same positions.

## T4. Incremental checking
- [ ] `elab/`: an API to check a package again from a previous result. It keeps the groups of the longest unchanged prefix of the order, by the keys above, and their objects, instances, `@simp` sets, methods, and namespaces, and truncates the environment after them. A check from a previous result must give the same package as a fresh check.
- [ ] Directives: their output is regenerated for every check, since it is cheap and depends on the whole package.
- [ ] Tests: for each file of `examples/`, `examples/exercises/`, and a few `std/` packages, a sequence of edits (insert a blank line in a proof, change a theorem's statement, break and fix a tactic, add and remove a declaration) gives the same diagnostics, records, and view as a fresh check after each edit.
- [ ] `BenchmarkEdit` in `lsp/`: an edit to the last theorem, to a theorem in the middle, and to a definition that others use, on a package of the size of `std/prelude/nat_order.gp`.
- Done when: the incremental check agrees with a fresh check in every test. The benchmark shows an edit to the last theorem of such a file checked in under 200 ms; if it does not, the per-declaration cache moves from §4 of the Roadmap into this milestone as a new task.

## T5. Proof state
- [ ] `elab/`: `Config.Info`, with the tactic, name, and subterm records described above. Recording costs nothing when it is nil: check this with the benchmarks of `cmd/goproof`.
- [ ] Goals are printed as the error notes print them (`noteTacticGoals`), one string per goal, with the locals and the target.
- [ ] `goproof/goals`: the goals before and after the tactic at a position, or `null` outside a proof. A tactic block `{ … }`, `for`, and `try` count as tactics, so the cursor inside a block shows the block's goals.
- [ ] Tests in `elab/`: golden files of the goals at each tactic of `elab/testdata/tactics.gp`, and in `lsp/`: the request at positions inside, between, and after tactics, and in a declaration with an error.
- Done when: every tactic of `examples/` and `examples/exercises/` has goals before and after it, and no position inside a proof returns an error.

## T6. Hover and definition
- [ ] Hover over a name: its kind, its full name, its type as `elab/print.go` prints it, and its doc comment. Over another subterm: its type. Over a tactic: the goals, as in the goal panel.
- [ ] Positions in views: objects of cached packages keep their file and position, through `cache/`.
- [ ] Go to definition of a name: in the package, in an imported package, or in `std/` and the prelude, written to the cache directory as above. Of a field or a method, of a constructor, and of a `var` parameter.
- [ ] Tests: hover and definition on names of the package, of an import, of the prelude, and on a promoted field (§6.7.3).
- Done when: hover and definition work on every name in `examples/exercises/sort.gp`.

## T7. Formatting and completion
- [ ] `textDocument/formatting` through `format/`: one edit that replaces the document, none if it is formatted already, and none if it has a syntax error.
- [ ] Completion of names in scope at the position: locals and hypotheses inside a proof, the package's names, imported names after `pkg.`, and those of the prelude; fields and methods after `x.`, by the type of `x` from the info records; keywords, and tactic names inside a proof block. Each item has its kind and type.
- [ ] Tests: formatting of a misformatted file, and completion after `xs.`, after `nat.`, and at the start of a tactic.
- Done when: the tests pass, and completion inside a proof of `examples/exercises/lists.gp` offers the hypotheses and the list methods.

## T8. VS Code extension
- [ ] `editors/vscode/`: `package.json`, a language configuration (comments, brackets, indentation), and a TextMate grammar for keywords, tactics, attributes, directives, comments, strings, and numbers.
- [ ] The client in `extension.js`, through `vscode-languageclient`: it starts `goproof lsp` (the path is a setting, `goproof` on `PATH` by default) and enables formatting on save.
- [ ] The goal panel: a webview beside the editor, updated when the cursor or the document changes, with a command to show it.
- [ ] `make vscode`, which runs `npm ci` and `vsce package`; `package-lock.json` is committed, `node_modules` is not. A Go test that the grammar is valid JSON and that its keyword and tactic lists match those of `syntax/`. CI builds the extension in a separate job.
- Done when: in VS Code, opening `examples/` shows highlighting and diagnostics, and the goal panel follows the cursor through a proof. Write down the manual check in `editors/vscode/README.md`.

## T9. Responsiveness
- [ ] Measure the time from a change to the diagnostics and to the goals at the cursor, on `examples/` and on a copy of `std/prelude/nat_order.gp` as a package, from a log of a scripted session.
- [ ] Fix what the profile shows: the debounce, work done again on every change (parsing, collecting, loading imports), and publishing.
- Done when: the goals at the cursor are shown under 200 ms after each keystroke on files of the size of `std/prelude/nat_order.gp`, measured by a test with a margin for CI.

## T10. Review
- [ ] README.md and `doc/Tutorial.md`: setting up the editor. CLAUDE.md: `lsp/`, `editors/`, `make vscode`, and the tests. Roadmap.md: §1, the table, and the gap "no editor support".
- [ ] Fuzz `FuzzLSP` and `FuzzCheck` for 3 minutes each, under the usual limits (CLAUDE.md).
- [ ] `go vet ./...`, `make lint`, `make test`, `make check`, `make asdl`, and `make -C doc`.
- Done when: all pass, CI is green, and this file's tasks are checked.
