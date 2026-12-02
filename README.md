# Goproof

[![CI](https://github.com/sergev/goproof/actions/workflows/ci.yml/badge.svg)](https://github.com/sergev/goproof/actions/workflows/ci.yml)

Goproof is a proof assistant with the look and feel of Go. You use it to write mathematical definitions and theorems, and to prove those theorems in a way a computer can check.

It is inspired by [Lean](https://lean-lang.org) and is based on dependent type theory, specifically a variant of the Calculus of Inductive Constructions. Propositions are types, and a proof is a term of that type. A small trusted kernel checks every proof, so a bug elsewhere in the tool cannot make a false theorem pass.

Goproof's syntax follows Go. Code is organized in packages and uses `func`, `type`, `struct`, and `interface`, with braces and no semicolons. A theorem's body is a block of tactics, and proofs can also be written directly as terms.

```go
package arith

// Addition on the predeclared natural numbers, by recursion on n.
func add(m, n Nat) Nat {
    switch n {
    case Zero:    m
    case Succ(k): Succ(add(m, k))
    }
}

// ZeroAdd is exported, because its name is capitalized, as in Go.
// The body of a theorem is a block of tactics.
theorem ZeroAdd(n Nat) add(Zero, n) == n {
    induction n {
    case Zero:        rfl
    case Succ(k, ih): unfold add; rewrite ih
    }
}
```

## Status

The checker works. A small trusted kernel, the elaborator, and tactics are in place, including the automation `simp`, `decide`, `omega`, and `auto`. A standard library is in [std/](std/): lists, options, finite numbers, orders, divisibility and primes, and sets, with the laws to prove textbook facts about them, as the [exercises](examples/exercises/) do. To start, read the [tutorial](doc/Tutorial.md). The language is specified in [doc/Language_Specification.md](doc/Language_Specification.md), with examples in [examples/](examples/). The trusted kernel is described in [doc/Kernel.md](doc/Kernel.md), the elaborator in [doc/Elaborator.md](doc/Elaborator.md), the tactics in [doc/Tactics.md](doc/Tactics.md), and the language server in [doc/Editor.md](doc/Editor.md). Words that may be new to Go programmers are explained in [doc/Terminology.md](doc/Terminology.md). The next steps are in [Roadmap.md](Roadmap.md).

## Building and installing

Goproof needs Go 1.24 or later, and nothing else. Get the source, then build and install:

```
git clone https://github.com/sergev/goproof.git
cd goproof
make            # builds ./goproof
make install    # installs it in ~/.local/bin
```

`make install BINDIR=/usr/local/bin` installs elsewhere; the directory should be in your `PATH`. Without `make`, `go install ./cmd/goproof` installs the binary in `$(go env GOPATH)/bin`.

To check that everything works, `make test` runs the tests, and `make check` checks the standard library and the examples.

## Usage

```
goproof check file.gp       # check a single file
goproof check examples      # check a package
goproof fmt -w file.gp      # format
goproof lsp                 # the language server, for editors
```

## Editor support

The [VS Code extension](editors/vscode/) shows the goals at the cursor in a panel beside the editor, reports errors as you type, and gives the type and documentation of a name on hover, go to definition, completion, and formatting. Build it with `make vscode`, which needs npm, and install it with `code --install-extension editors/vscode/goproof-*.vsix`. Other editors can use `goproof lsp`, a language server described in [doc/Editor.md](doc/Editor.md).

## License

Goproof is released under the MIT License. See [LICENSE](LICENSE).
