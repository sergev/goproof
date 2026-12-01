# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project state

Goproof is a proof assistant with Go-like syntax. It is based on dependent type theory, in the spirit of Lean 4. The language is specified in [doc/spec.md](doc/spec.md), with examples in `examples/`. Implementation follows [Roadmap.md](Roadmap.md). The current milestone's tasks are in `todoN.md`, with task IDs `T1`, `T2`, and so on.

doc/spec.md is the source of truth for the language, and Roadmap.md for milestones M1–M13. Refer to milestones by ID (for example "M2 kernel"). When a design decision changes, update the spec, and Roadmap.md if it affects the plan.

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

Only `kernel/` is trusted. The parser (`syntax/`), the elaborator (`elab/`), and the tactics (`tactic/`) all produce core terms. The kernel re-checks every declaration before adding it to the environment. Two consequences:

- Never add shortcuts that let the elaborator or tactics put declarations into the environment without kernel checking.
- Keep the kernel small. Unification, type class resolution, `switch` compilation, and termination checking belong in `elab/`, not in the kernel.

Kernel tests must include cases the kernel has to reject: non-positive inductive types, universe inconsistencies, and ill-typed terms.

The kernel (`kernel/`, about 3k lines) follows the Lean 4 kernel:
- **Terms and levels.** `expr.go` and `level.go` define terms and universe levels. Free variables carry their own type.
- **Environment.** `env.go` holds the environment; the `Add*` methods are the only way in.
- **Checking.** A `checker` per declaration does type inference (`check.go`), reduction (`reduce.go`), and definitional equality (`defeq.go`). Internal failures `panic(*Error)` and are recovered at the API boundary.
- **Inductive types.** `inductive.go` checks inductive groups, and `rec.go` generates their eliminators.
- **Built-ins.** `nat.go` builds Nat, Bool, and literal arithmetic; `str.go` handles string literals; `quot.go` adds quotients.
- **Tests.** Tests build terms with the closure DSL in `kernel/dsl_test.go` and the test prelude in `kernel/prelude_test.go`.

## Commands

The code is one Go module, `goproof`, with a minimum of Go 1.24 and no dependencies beyond the standard library. Use the standard Go tooling:

```
go build ./...
go test ./...
go test ./kernel -run TestName   # single test
go vet ./...
```

The abstract syntax of the language is in `doc/grammar.asdl`, and the AST of the package `syntax/` in `doc/ast.asdl`. Keep both in sync with the implementation as it develops, in the same commit as the code change:
- **`doc/ast.asdl`** changes with every change to the AST types in Go.
- **`doc/grammar.asdl`** changes with every change to the syntax, together with the EBNF in `doc/spec.md`.

After changing either, validate it (needs the Python package `pyasdl`):

```
scripts/validate_asdl.py doc/ast.asdl
```

Fuzz only with CPU and memory limits; an unbounded run can exhaust the machine:

```
(ulimit -v 3000000; GOMAXPROCS=2 GOMEMLIMIT=1GiB nice -n 19 go test -run='^$' -fuzz=FuzzKernel -fuzztime=3m -parallel=2 ./kernel/)
```

Parser and formatter tests are planned as golden tests over `testdata/*.gp` files that must round-trip. The examples in `examples/` must check as one package. The negative examples in `examples/errors/` are checked file by file against their `// ERROR "regexp"` comments, following the Go compiler's test convention (see `examples/errors/README.md`). The end-to-end check is planned as `goproof check ./std/...`, which must pass with no `sorry`.
