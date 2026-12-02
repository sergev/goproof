# Theorem Proving in Lean 4, in Goproof

These packages port examples and exercises from [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/) by Jeremy Avigad, Leonardo de Moura, Soonho Kong, and Sebastian Ullrich, with contributions from the Lean Community. The book is licensed under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0). The ports are derived from its examples and follow its order.

Each chapter is one package, importing only the standard library. The names follow Goproof's conventions: `and_swap` becomes `AndSwap`, and the book's unnamed `example`s get names. A Lean `variable` is a `var` declaration (spec §6.4).

```
goproof check examples/tpil/...
```

`TestTPiL` in `cmd/goproof` checks every package, with no errors and no `sorry`.

| Package | Chapter |
|:---|:---|
| [props](props) | Propositions and Proofs, with all exercises |
| [quant](quant) | Quantifiers and Equality, with all exercises |

## Gaps

These are the examples that are left out or written differently, because Goproof lacks something:

| Example | Missing | Workaround | Milestone |
|:---|:---|:---|:---|
| `#check t1 p q` with section variables | `var` variables are not in scope in directives | `#check func(p, q Prop) { T1[p, q] }` | — |
| `fun (h : (p ∧ q) ∨ (p ∧ r)) => …` | a parameter type that starts with `(` parses as a call: `h (a) \|\| b` is `h(a) \|\| b` | drop the parentheses: `h p && q \|\| p && r` | — |
| `suffices` | a term or tactic form | `apply` a function literal, then `show` | — |
| `calc a = b < b + 1 ≤ c + 1 < d` | **bug**: a `<` step followed by a `<=` step on `Nat` builds an ill-typed term, which the kernel rejects | the chain takes `<=` first | — |
| `rw [Nat.add_mul]` on `x * x + y * x + (x + y) * y` | **bug**: `rewrite` stops at the first subterm with the rule's head (`x * x`) when its arguments do not unify, instead of trying the next one | explicit arguments: `Nat.RightDistrib(x, y, y)` | — |
| `Nat.le_trans h1 h2` | receiver-style lemmas, such as `(i Nat) LeTrans(j, k Nat, …)`, take the numbers explicitly | `Nat.LeTrans(_, _, _, h1, h2)` | M15 |
| `‹p›`, `infix " \| "` | user notation | `assumption`, a named `Divides` | long term |
