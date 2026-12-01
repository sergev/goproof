# Goproof Roadmap

## Overview
Goproof is a new proof assistant, built from scratch. It works like Lean: dependent type theory, proofs are terms, a small trusted kernel and an untrusted elaborator with tactics. Its syntax and feel follow Go: packages, `func`, `type`, `struct`, `interface`, brace blocks, automatic semicolons, and a `gofmt`-style formatter.

Design decisions:
- **Implementation language:** Go.
- **Core theory:** a Lean-like Calculus of Inductive Constructions. It has a universe hierarchy and an impredicative, proof-irrelevant `Prop`. It supports inductive families and definitional eta.
- **Proof style:** both styles are supported, with tactics as the main one. A theorem's body is a tactic block, `proof { ... }` embeds tactics in a term, and proof terms are also accepted.
- **Scope:** proofs only. There is no code generation. A small kernel evaluator for `#eval`/`#reduce` is enough.

## 1. Language sketch (surface syntax)

The full language is specified in `doc/spec.md`, with examples in `examples/`.

```go
package arith

// Structural recursion through switch, on the predeclared Nat
func add(m, n Nat) Nat {
    switch n {
    case Zero:    m
    case Succ(k): Succ(add(m, k))
    }
}

// A theorem's statement is a proposition; its body is a tactic block
theorem ZeroAdd(n Nat) add(Zero, n) == n {
    induction n {
    case Zero:        rfl
    case Succ(k, ih): unfold add; rewrite ih
    }
}

// Indexed family; the parameter A goes in brackets, the index n in parentheses
type Vec[A Type] inductive(n Nat) {
    Nil                      : Vec[A](0)
    Cons(x A, xs Vec[A](n))  : Vec[A](n + 1)
}

// Type classes as Go interfaces; structures as structs
type Monoid[M Type] interface {
    one M
    mul(a, b M) M
    mulOne(a M) mul(a, one) == a
}
```

Mapping of concepts:

| Goproof syntax | Core concept |
|---|---|
| `func(x A) B` (as a type) | Π-type; arrow when not dependent |
| `forall(x A) P(x)` / `exists(x A) P(x)` | sugar over Π / `Exists` |
| `[T Type]` params | implicit arguments |
| `var [A Type]` | variables shared by the following declarations |
| `Type`, `Type(1)`, `Prop`, `Sort(u)` | universes |
| `interface` | type class (instance resolution) |
| `struct` | single-constructor inductive with projections |
| `package` / `import` | namespaces and modules |
| `axiom` | explicit trust escape hatch |

The grammar is written in EBNF and kept in `doc/spec.md`. It uses Go-style lexing with automatic semicolon insertion.

## 2. Architecture (Go module `goproof`)

```
cmd/goproof/      CLI: check, reduce, eval, fmt, repl
syntax/           lexer, parser (hand-written recursive descent), AST, positions
format/           gofmt-like pretty printer
kernel/           TRUSTED: terms (de Bruijn + locally nameless), levels,
                  environment, whnf, defeq, type inference, inductive
                  decls (positivity, recursor generation), Quot, axioms
elab/             surface → core: metavariables, unification (pattern
                  fragment + heuristics), implicit args, coercions,
                  instance resolution, switch → casesOn/recursors,
                  structural & well-founded recursion, termination check
tactic/           proof state, goals, tactic interpreter; core tactics
module/           package loading, dependency graph, .gpo cache of
                  checked declarations
std/              standard library written in Goproof
lsp/              language server (later)
```

Trust boundary: only `kernel/` is trusted. Everything else produces core terms, and the kernel re-checks every declaration before adding it to the environment.

## 3. Milestones

- **M1. Spec and examples.** Write `doc/spec.md` (grammar plus informal semantics) and about 10 target example files covering Nat, List, Eq, Vec, and a few theorems. These double as acceptance tests.
- **M2. Kernel.** Done: `kernel/`.
  - Expressions: `Sort`, `Const`, `Var`, `App`, `Lam`, `Pi`, `Let`, literals, projections.
  - Universe levels with `max`/`imax`.
  - Reduction (β, δ, ζ, ι) and definitional equality, including eta and proof irrelevance.
  - Inductive families: strict positivity, universe checks, automatic recursors, `Eq`, `Quot`.
  - Tested from Go with hand-built terms.
- **M3. Frontend.** Lexer, parser, AST, and pretty printer, with golden tests that round-trip through `fmt`.
- **M4. Basic elaborator.** Explicit-only terms, definitions, and theorems are checked through the kernel. Result: `goproof check` on simple files.
- **M5. Full elaborator.** Metavariables, unification, implicit `[...]` args, auto-bound implicits, and error messages with positions.
- **M6. Pattern matching and recursion.**
  - Compile `switch` to `casesOn` and recursors.
  - Structural recursion first, then well-founded recursion with `decreasing` hints.
  - Mutual inductives and mutual recursion.
  - Later: nested inductive types, translated into mutual ones in the elaborator.
- **M7. Tactic framework.**
  - Proof-state monad and `proof { }` blocks.
  - Tactics: `intro`, `exact`, `apply`, `rfl`, `rewrite`, `cases`, `induction`, `have`, `show`, `calc`, `constructor`, `exists`, `contradiction`, and `sorry`.
  - Tactic combinators.
- **M8. Stdlib bootstrap.**
  - `std/logic`: And, Or, Not, Iff, Exists, classical axioms.
  - Data types: `std/nat`, `std/int`, `std/list`, `std/eq`.
  - Algebraic hierarchy via interfaces.
- **M9. Modules and tooling.** Packages and imports, `.gpo` caching, `goproof check ./...`, and the formatter.
- **M10. Classes, structures, and notation.**
  - Interface instance resolution and struct projections and inheritance.
  - Operators (`+`, `*`, `==`, `<=`) dispatched through classes.
  - Coercions.
- **M11. Automation.**
  - `simp` with `@simp` lemma sets and `decide`.
  - Linear arithmetic over Nat/Int (`omega`).
  - A basic `auto`/search tactic.
- **M12. IDE.** An LSP that shows goals at the cursor, hover types, and diagnostics, plus a VS Code extension.
- **M13. Optional hardening.**
  - An export format and an independent second checker.
  - Proof-term size and performance work.
  - A Mathlib-style library growth path.

## 4. Key risks and design notes
- **Kernel correctness matters most.** Keep it small, around 3–5k lines of Go. Fuzz it, and keep a suite of "must reject" cases: non-positive inductives, universe inconsistencies, and non-terminating definitions.
- **Performance.** Defeq and whnf need caching, hash-consing of expressions, and lazy delta unfolding by definition height, as in Lean.
- **Go-feel versus math notation.** Keep the core syntax Go-like. Add a constrained notation mechanism later rather than Lean's fully extensible syntax.
- **Error messages** are a key usability feature. Design source positions and metavariable provenance into the elaborator from the start.

## 5. Testing
- Each package gets `go test ./...` unit tests. Kernel tests include negative cases.
- Parser and formatter golden tests use `testdata/*.gp` files and must round-trip.
- Integration: `goproof check ./std/...` must pass with no `sorry`. The example files from M1 must check, and deliberately broken copies must fail with the expected errors.
- Later, CI runs the stdlib check and fuzzes the kernel.
