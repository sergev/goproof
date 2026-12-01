# Goproof

Goproof is a proof assistant with the look and feel of Go. You use it to write mathematical definitions and theorems, and to prove those theorems in a way a computer can check.

It is inspired by [Lean](https://lean-lang.org) and is based on dependent type theory, specifically a variant of the Calculus of Inductive Constructions. Propositions are types, and a proof is a term of that type. A small trusted kernel checks every proof, so a bug elsewhere in the tool cannot make a false theorem pass.

Goproof's syntax follows Go. Code is organized in packages and uses `func`, `type`, `struct`, and `interface`, with braces and no semicolons. Proofs go in `proof { ... }` blocks of tactics, or you can write them directly as terms.

```go
package nat

type Nat inductive {
    zero
    succ(n Nat)
}

func add(m, n Nat) Nat {
    switch n {
    case zero:    m
    case succ(k): succ(add(m, k))
    }
}

theorem zeroAdd(n Nat) add(zero, n) == n {
    proof {
        induction n {
        case zero:        rfl
        case succ(k, ih): simp [add]; rewrite ih
        }
    }
}
```

## Status

Goproof is at the design stage, and the syntax above is a draft that may change. The planned milestones are in [Roadmap.md](Roadmap.md).

## Implementation

The checker is written in Go. Goproof is for proofs only: it does not compile programs into executables.
