# Goproof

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

Goproof is at the design stage. The language is specified in [doc/spec.md](doc/spec.md), with examples in [examples/](examples/). The planned milestones are in [Roadmap.md](Roadmap.md).

## Implementation

The checker is written in Go. Goproof is for proofs only: it does not compile programs into executables.

## License

Goproof is released under the MIT License. See [LICENSE](LICENSE).
