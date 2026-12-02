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
| [axioms](axioms) | Axioms and Computation, with the axioms of the standard library |
| [classes](classes) | Type Classes |
| [indtypes](indtypes) | Inductive Types, with all exercises (`inductive` is a keyword) |
| [recursion](recursion) | Induction and Recursion, with all exercises |
| [structs](structs) | Structures and Records |
| [tactics](tactics) | Tactics, with exercise 2; the goals of The Conversion Tactic Mode; sections, implicit arguments, and attributes from Interacting with Lean |

## Gaps

These are the examples that are left out or written differently. The bugs that the ports found have been fixed; what remains are rules of the language, and features of later milestones.

**Rules of the language:**

| Example | Rule | Written as |
|:---|:---|:---|
| `fun (h : (p ∧ q) ∨ (p ∧ r)) => …` | a parameter type that starts with `(` reads as a call: `h (a) \|\| b` is `h(a) \|\| b` | `h p && q \|\| p && r` |
| `match b with \| false => …` with a user `Bool` whose constructors are `False` and `True` | predeclared names come before the constructors of the expected type (spec §5.1) | `MyBool.False` |
| `def double := x + x` with `variable (x : Nat)` | a `var` used only in a body is an error (spec §6.4) | `Double(x Nat)` |
| `funext fun a => …`, a function literal in a statement | a function literal in a header context is parenthesized (spec §5.12) | `(func(x A) { … }) == …` |
| `default` as a member name | `default` is a keyword | `Default` |
| `simp [even]` to unfold one step and close the goal | `unfold` does not try `rfl`, as in Lean | `simp Even` |
| `Nat.le_trans h1 h2` | the laws of `Nat` are methods that take the numbers | `Nat.LeTrans(_, _, _, h1, h2)` |
| `cases d <;> rfl`; `first \| t1 \| t2`, `any_goals`, `repeat` | Goproof's combinators | `cases d; all { rfl }`; `try { t1 } else { t2 }`, `all`, `for` |
| `termination_by`, `decreasing_by` | — | `decreasing {x, y}`; the default proof handles the book's obligations |
| `deriving Repr` | — | `#eval` prints any value |

**Later milestones:**

| Example | Missing | Written as | Milestone |
|:---|:---|:---|:---|
| `injection h with h'` | `injection` | `Nat.SuccInj`, or `NoConfusion` | M14 |
| `intros`, `rename_i`, `unhygienic` | names for hypotheses introduced without names | named in `intro` | M14 |
| `generalize`, `split`, `funext`, `simp at *`, `simp [-h]`, `simp +arith`, `+contextual` | tactics and options | `cases` on the term, `omega` | M14, M17 |
| `Tuple`, `swap_sum` (`Subtype`, `Sum`) | library | left out, or defined locally | M15 |
| `suffices` | a term or tactic form | `apply` a function literal, then `show` | — |
| `‹p›`, `infix " \| "` | user notation | `assumption`, a named `Divides` | long term |
| `conv => lhs; arg 2; rw [h]` | `conv` | `rewrite` with the rule's arguments given | long term |
| `{ p with y := 3 }`, `{ p, q with x := 6 }` | structure updates | the fields copied | long term |
| `fun_induction ack`, `fun_cases f` | functional induction | nested `induction`, or `cases` on each argument | long term |
| `where`, `let rec` | local recursive functions | top-level functions | long term |
| `Hidden.Nat` with numerals | `OfNat` for user types in examples | `MyNat`, without numerals | — |
| `CoeSort`, `CoeFun`, `CoeDep`, `Coe Bool Prop` | coercions are inserted only by conversions | `S.carrier`, `f.mor` | — |
| `outParam`, `@[default_instance]`, `local`/`scoped` instances, `ToString`, `Float` | — | left out; a named instance passed by key stands for a local one | — |
