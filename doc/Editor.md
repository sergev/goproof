# The Goproof Language Server

This document describes `goproof lsp`, the language server of Goproof, and the VS Code extension that uses it. It says what the server offers an editor, how it keeps the checker's results up to date as a file is edited, and how it shows the proof state. The language itself is defined in [Language_Specification.md](Language_Specification.md), cited here as "spec"; the elaborator is described in [Elaborator.md](Elaborator.md), and the kernel in [Kernel.md](Kernel.md).

## 1. Purpose

A proof is written against a proof state that the source does not show: the goals and hypotheses between tactics. Without an editor, the only views of it are error messages and `trace` (spec §7.9). The server shows the state at the cursor while the proof is being written, and reports errors as the user types.

The server is part of the checker, not a separate program. It uses the same packages: `module/` to load, `elab/` to elaborate, and `kernel/` to check. It changes nothing about trust: every declaration it shows as checked was added to the environment by the kernel, as with `goproof check`.

| Package | Contents |
|:---|:---|
| `lsp/` | the protocol, the document store, the checking of packages, and the requests |
| `limit/` | the guard of memory, time, and cancellation, shared with `goproof check` |
| `cmd/goproof` | the command `goproof lsp` |
| `elab/` | incremental checking (`Config.Prev`, `reuse.go`) and the info records (`Config.Info`) |
| `kernel/` | `Truncate`, `Next`, and `Readd`, which put back the declarations of the previous check |
| `module/` | the overlay of open documents |
| `editors/vscode/` | the VS Code extension |

## 2. Running the server

`goproof lsp` talks the Language Server Protocol 3.17 over its standard input and output. The editor starts it, one per workspace. Its options:

| Option | Meaning |
|:---|:---|
| `-maxmem size` | the memory limit, as for `goproof check` (4GiB by default) |
| `-timeout d` | the time limit of one declaration or directive (10s by default) |
| `-log file` | a log of the messages and of the time each check takes; standard output carries the protocol |
| `-cache=false` | do not use the `.gpo` cache |

The server uses only Go's standard library. Messages are framed by a `Content-Length` header and coded with `encoding/json`. It implements JSON-RPC 2.0 requests, responses, notifications, and errors, and `$/cancelRequest`.

## 3. Capabilities

The server implements only what the editor features need:

| Method | What it does |
|:---|:---|
| `initialize`, `initialized`, `shutdown`, `exit` | the life cycle |
| `textDocument/didOpen`, `didChange`, `didClose`, `didSave` | the document store; documents are synced in full |
| `textDocument/publishDiagnostics` | errors, warnings, and notes, sent by the server (§6) |
| `goproof/goals` | the proof state at a position (§7) |
| `textDocument/hover` | the type and doc comment of a name, or the type of a subterm (§8) |
| `textDocument/definition` | where a name is declared, also in `std/` (§8) |
| `textDocument/completion` | names in scope, fields and methods, keywords, and tactics (§8) |
| `textDocument/formatting` | the formatter of `goproof fmt` |
| `workspace/didChangeWatchedFiles` | changes to `.gp` files on disk |

A request that comes before `initialize` or after `shutdown` gets an error. A malformed message gets an error response if it has an id, and is dropped otherwise. The server never stops on bad input.

### 3.1 Positions

The checker counts positions in bytes (`syntax.Pos`), and LSP in lines and characters. LSP counts characters in UTF-16 code units, unless client and server agree on another encoding (`general.positionEncodings`). The server offers `utf-8` when the client accepts it, and otherwise converts each position within its line. A character outside the Basic Multilingual Plane is two UTF-16 units and four bytes.

A diagnostic of the checker has a position, not a range (spec Appendix B). Its range in LSP is the token that starts at the position, or the rest of the line if no token does.

## 4. Documents and packages

### 4.1 Unsaved buffers

The document store holds the text of each open document by its path. The module loader (`module.Loader`) takes them as an overlay (`Overlay`): when it reads a file that is open, it reads the document instead, and a document that is not on disk yet joins the package of its directory. So the package of the edited file, and the packages that import it, see the buffers, saved or not. The overlay applies to the standard library when it is on disk (`StdDir`), not to the embedded one.

The package of a document is its directory, as for `goproof check dir`. A document in a `testdata` directory is checked alone, as a package of one file, since `goproof check` skips those directories and `errorcheck_test.go` checks their files one by one. A document with no file path, as an unsaved new one, is not checked.

### 4.2 What is checked

On a change to a document, the server checks the package that contains it, on top of the packages it imports, and then the packages of the open documents that import it. A package with a syntax or load error is not elaborated, as with `goproof check`: its diagnostics are those errors, and the proof state keeps the results of the last check that elaborated it.

- **Imports** are checked once per session, from the `.gpo` cache when it is up to date, and kept in memory: their `elab.Package` and their records in the environment. Replaying from the cache runs the kernel again, which can take as long as elaborating, so it is not done per change.
- **The edited package** is elaborated on top of its imports, after `env.Truncate` to the record count of the imports, and with the elaborator's state kept from the previous check (§5).
- **A change to an imported package**, in a buffer or on disk, invalidates it and every package that imports it, in the order of the loader. They are checked again before the package that was being edited.

There is one environment per session. It holds the prelude, loaded once, then the packages in the order they were first checked. Invalidating a package truncates the environment from its first record; the packages after it are checked again when a document needs them.

### 4.3 The standard library

The standard library is embedded in the checker (`std.go`), and its files have names like `std/list/perm.gp` that are not paths on disk. To point into it, the server writes the embedded files once to `<cache>/std/<hash>/`, read-only, where `<cache>` is the directory of the `.gpo` cache and `<hash>` the hash of the files. Locations in `std/` name files there. When the workspace is itself in a standard library on disk, the server reads that one instead, as `goproof check` does (`stdFS`).

## 5. Incremental checking

The elaborator checks a package's declarations in groups (`order.go`): the strongly connected sets of their dependency graph, with the instances first, then the `@simp` theorems, then the rest in source order as far as dependencies allow (Elaborator.md §4). This order is not the order of the file, and an edit can change it.

Most of the cost of a check is in two places: the kernel checking each declaration, and the tactics of each proof. Incremental checking saves both, for the declarations before the first one that changed, and leaves everything else to the usual elaboration:

- **The environment keeps the previous check.** Before checking the edited package again, the server truncates the environment to the end of its imports. `Env.Truncate` keeps the records it removed, those of the previous check of the package, until the next `Add` (Kernel.md §8).
- **The elaborator elaborates the package as usual**, from its new source, with the previous check as `Config.Prev`. Objects, positions, instances, `@simp` sets, and diagnostics are all built again.
- **Declarations are put back, not checked.** Where the elaborator would add a declaration (`addTheorem`, `addDefinition`, and so on, in `elab/reuse.go`), it first calls `Env.Readd` with its record. If the record equals the next one kept, the kernel puts it back without checking it, since the environment is as it was when it was checked. Otherwise the kernel checks it as usual, which drops the records kept: from the first declaration that differs on, everything is checked.
- **Proofs are taken over.** Before running the tactics of a theorem that is not recursive, the elaborator compares a hash of what the proof depends on besides the declarations before it with the one of the previous check: the theorem's source, the `var` declarations in scope, the imports of its file, and the package's `@simp` theorems and instances so far. If they are equal, and the next record kept is the theorem with the same statement, the theorem takes its proof from the record, and `Readd` puts it back. Theorems whose proofs had diagnostics in the previous check, as a `sorry` warning, are elaborated again.

So an edit inside a proof elaborates the declarations before it in the order without their proofs and without the kernel, runs the tactics of the edited proof, and checks it and the declarations after it in full. An edit that changes nothing but positions puts back every declaration. Directives are elaborated again on every check, since they are cheap and depend on the whole package.

A check from a previous result gives the same diagnostics, records, and view as a fresh check. The tests compare the two after each edit of a sequence (§10). `BenchmarkEdit` measures an edit to a proof: about 20 ms for the packages `std/nat` and `examples/exercises`, whose fresh checks take 1.7 s and 0.4 s.

An edit to a group early in the order makes all later groups be checked again, even those that do not depend on it. The alternative is a cache per declaration, from the long-term list of the Roadmap: keep every group whose declarations are unchanged, wherever it is in the order. It needs a way to remove declarations from the middle of the environment, which the kernel does not have.

## 6. Diagnostics, cancellation, and limits

A change starts a check after a short pause (25 ms), so that fast typing does not start a check per keystroke. A new change cancels the check in progress: the server sets an interrupt (`Config.Interrupt`, `Env.SetInterrupt`), which the kernel calls every 4096 steps and the elaborator in its long loops. The canceled check stops at once, and its diagnostics are dropped. What it checked serves the next check: the environment is truncated after the imports, so that `Truncate` keeps its records, followed by those of the check before that it did not reach (Kernel.md §8), and `Package.KeepProofs` completes its proof keys with those of the theorems it did not reach. Without this, a check canceled by fast typing would leave the next one more to do, which would be canceled in turn.

The same interrupt enforces the limits:
- the memory limit, with the guard of `goproof check -maxmem`;
- a time limit per declaration or directive, so that a reduction that runs long without allocating, as `#eval ack(4, 2)`, stops. `goproof check -timeout` sets the same limit (spec §6.1).

The guard is the package `limit/`: `Check` is the interrupt, `Begin` restarts the clock as each group and directive starts (`elab.Config.Begin`), and `Cancel` may be called from another goroutine.

A limit stops the package with one error at the running tactic, directive, or declaration (`elab/interrupt.go`), as in `goproof check`.

Diagnostics are published per file, after the check of the package, for its files and those of the imports checked with it. A note becomes `relatedInformation` of its diagnostic, or a line of its message if it has no position. The document checked always gets its list, and other files get theirs when it changed, so a file whose diagnostics went away gets an empty list. Files of the embedded standard library get none. Diagnostics are not published before the check is done: a partial list would make the errors of later declarations disappear and come back. The proof state is (§7.2): after each group, at most every 20 ms, the server updates the snapshot of the goals (`elab.Config.Checked`), so that the goals of a declaration come as soon as it is checked, before the declarations after it.

A session keeps every source it parses, in its file set, and a proof taken over keeps the elaborator that recorded its goals. So when the sources parsed exceed 256 MiB, or the heap half the memory limit, the next check starts afresh, from the prelude.

## 7. The proof state

### 7.1 Info records

With `Config.Info` set, the elaborator records in it (`elab/info.go`), for each declaration it elaborates:
- each tactic it runs, by its span, with the goals before and after it;
- the tactic block of each proof, and the clause of each case of `cases`, `induction`, and `if`, as tactics too;
- each name, by its span, with the object it denotes, and each elaborated subterm, by its span, with its type (§8).

The goals of a tactic are printed when it is recorded, since the tactics after it assign their metavariables. Each goal is printed as the notes of a tactic error print it (`goalString`): its hypotheses, one per line, and its target after `|-`. A tactic that stopped with an error has no goals after it; one that reported an error and went on, as `exact` with an unknown name, is marked as failed too. A proof taken over from the previous check (§5) runs no tactics: its records are those of the previous check, moved to its new position.

With `Config.Info` nil, nothing is recorded or printed, and the check costs what it did before. Recording costs little: `BenchmarkEdit` takes the same time with it.

### 7.2 Goals at a position

The request `goproof/goals` takes a document and a position, and returns:

```json
{"before": ["n Nat\nm Nat\nh n < m\n|- n + 1 <= m"], "after": [], "failed": false, "range": {...}}
```

`before` and `after` are the goals before and after the tactic at the position, one string per goal; `range` is the tactic's span. The tactic at a position is the innermost one whose span contains it, ends included. In a block, at a position after one of its tactics and not in another, it is the last tactic before the position, whose goals after it are the state there. So a position inside a block or a case that has no tactic yet shows the goals of the block or case. Outside a proof, the result is `null`.

A declaration with an error still has records for the tactics that ran.

The worker keeps, for each file of the package checked, the text it checked and the spans of its tactics with their goals, in byte offsets, and updates it as the check goes on (§6). Requests read this snapshot, not the checker's state. A request about the proof state runs in a goroutine of its own, and waits up to two seconds for the checks scheduled, so that right after an edit it answers for the new text; `goproof/goals` stops waiting as soon as the snapshot is of the current text and has goals at the position. If the text has changed since the snapshot, positions are mapped through the change: before and after the part that changed they move with the text, and in it they go to its start. A package with a syntax error keeps the snapshot of its last check.

## 8. Hover, definition, and completion

With `Config.Info`, the elaborator also records, in `Info.Terms`, each name it resolves and each expression it elaborates, by its span: a name of an object (of the package, an import, or the prelude, and a `var` parameter) with the object, a local with its name, the name of an imported package with its path, and every expression with its type. Names that tactics list, as in `simp` and `unfold`, and the types that name namespaces, as `List` in `List.Cons`, count as names. Types are printed when a request asks, with the metavariables of their declaration as they ended. Printing reads the environment, so the requests that print run on the worker goroutine, between checks (`workspace.do`); they first make sure that the last check is of the document's package.

**Hover** over a name shows its kind, its full name, and its type as `elab/print.go` prints it, then its doc comment, found by parsing the file it is declared in. Over a local, it shows its type; over another expression, the innermost one, its type; over a package name, its import path; over a tactic, its goals, as in §7.2.

**Definition** of a name gives the position of its declaration: in the package, in an imported package, or in `std/` and the prelude (§4.3). Fields, methods, constructors, and `var` parameters have positions too; a constructor that a structure declares implicitly is at the structure's name. Objects of a package loaded from the `.gpo` cache carry their file and offset in its view (`ObjectView.File`, `Offset`). The kernel's built-ins, `Nat` and `Bool` with their constructors and operations, have no source and no definition.

**Completion** offers, at the position, the names that start with the identifier before it:
- after a dot, what may follow the expression before it: the exported names of an imported package, the constructors, members, and methods of a type, or the fields and methods of the type of a value (`TermInfo.Members`, `Package.Members`). If the last check did not see that expression, as when the dot was just typed and the file does not parse, the name before the dot is taken from the text: an import, a hypothesis of the goal there, whose type names a type, or a type;
- otherwise, inside a proof, the hypotheses of the goal at the position, and at the start of a tactic, the tactics (`syntax.TacticNames` and the keywords that start tactics); and everywhere, the package's names, the imported packages, the prelude's exported names, and the keywords (`syntax.Keywords`).

Each item has its kind and, for the first 200, its type.

**Formatting** replaces the document with the output of `format/`. A document that is formatted gets no edit, and one with a syntax error gets none either.

## 9. The VS Code extension

The extension is in `editors/vscode/`. It is plain JavaScript, with no build step, and one dependency, `vscode-languageclient`, installed with npm. npm is needed to build the extension, not to build or test the checker. It has:
- a language configuration (comments, brackets, indentation) and a TextMate grammar (`syntaxes/goproof.tmLanguage.json`) for keywords, universes, tactics, attributes, directives, declarations, comments, strings, and numbers;
- the client (`extension.js`), which starts `goproof lsp` with the options of the setting `goproof.serverArgs` (the command is the setting `goproof.path`, `goproof` on `PATH` by default), restarts it if it exits, and watches `.gp` files on disk; formatting on save is on by default for Goproof files;
- the goal panel, a webview beside the editor, which asks for `goproof/goals` 100 ms after the cursor or the document changes, and shows the goals before and after the tactic at the cursor.

`make vscode` runs `npm ci` and packages a `.vsix` with `vsce`; `code --install-extension` installs it. Other editors use the server directly. `editors/vscode/README.md` describes the settings and the check by hand that the tests cannot do.

## 10. Testing

- **Protocol:** sessions over in-memory pipes, from `initialize` to `exit`, with malformed headers and bodies, unknown methods, and requests after `shutdown`; the fuzz target `FuzzLSP` on the reader and the dispatcher.
- **Positions:** conversions in both encodings on lines with non-ASCII characters, and with characters outside the Basic Multilingual Plane.
- **Diagnostics:** the files of `examples/testdata/errors/`, opened in the server, have the errors that `errorcheck_test.go` expects, at the same positions.
- **Incremental checking:** sequences of edits on `examples/`, `examples/exercises/`, and packages of `std/` give, after each edit, the same diagnostics, records, and view as a fresh check.
- **Proof state:** golden files of the goals at each tactic of `elab/testdata/tactics.gp`, and requests at positions inside, between, and after tactics.
- **Responsiveness:** `BenchmarkEdit` measures a check after an edit to a theorem at the end and one in the middle. `TestResponsiveness` types into a proof, a keystroke at a time, and asks for the goals at the cursor after each: on `std/order` (the size of `std/prelude/nat_order.gp`), `examples/exercises`, and `std/nat`, the median is about 50 ms, of which 25 ms are the pause; the budget is 200 ms, three times that on CI. `TestResponsivenessEarlyChange` changes the first proof of `std/nat`, which makes the kernel check the rest of the package again, and gets its goals within the budget too.
- **Extension:** a Go test (`syntax/grammar_test.go`) that the grammar is valid JSON, and that its keywords and tactics are those of `syntax/`; `npm test` in `editors/vscode`, which talks to `goproof lsp` through `vscode-jsonrpc`, the protocol library of the VS Code client. CI runs both. The rest is checked by hand, as `editors/vscode/README.md` describes.
