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
| `rw [add_succ]` on `m + (n + succ k)`, `rw [cons_append]` | **bug**: `rewrite` unfolds definitions to make a rule match, as `n + Succ(k)` into `Succ(…)`, and puts the unfolded internal term into the goal | explicit arguments, or `unfold` | — |
| `simp [length]` on `length (x :: xs) + length (y :: ys)` | **bug**: `unfold f` rewrites only the first instance of an equation of `f`, though the spec says every occurrence whose arguments select a case; naming `f` twice does not help | `show` the unfolded goal | — |
| `contradiction` on `h : 7 = 4` | `contradiction` does not tell distinct literals apart | `omega` | M14 |
| `injection h with h'` | `injection` | `Nat.SuccInj`, or `NoConfusion` | M14 |
| `cases d <;> rfl` | `<;>` | `cases d; all { rfl }` | — |
| `def mul … := … mul m k + m` with `instance : Mul Nat` | an instance and the function it names are checked before another instance of the package that the function's body needs (`Add[MyNat]` for `+`) | call `Add` directly | — |
| `match b with \| false => …` with a user `Bool` whose constructors are `False` and `True` | in a result, unqualified `False` and `True` name the prelude's propositions, not the constructors of the expected type | `MyBool.False` | — |
| `Nat.max`, `if` lemmas (`if_pos`, `if_neg`) | library | local `max`, `IteSame`, `IteNeg` | M15 |
| `Hidden.Nat` with numerals (`OfNat`) | — | `MyNat`, without numerals | — |
| `map f (cons a as) (cons b bs)` on two `Vect α n` | **bug**: a `switch` on two values of one indexed family does not solve the index equation between them; the error shows both types as `Vect[C](_ + 1)` | a nested `switch` | — |
| `#reduce fib 50` | the kernel does not share the values that `BRecOn` stores, so `Fib` takes exponential time: `Fib(25)` takes seconds | `#reduce Fib(20)` | long term (kernel sharing) |
| `#eval natToBin 1234567`, `ack 3 3` | evaluation through `WellFounded.Fix` unfolds the accessibility proof, in steps that grow with the measure | `NatToBin(1000)`, `Ack(2, 5)` | — |
| `simp [h]` on `if h : c then … else …` with `h : c` | `simp` does not rewrite the condition of a dependent `if` | a local lemma `DitePos` | M17 |
| `simp [even]` to unfold one step | `unfold` does not close the goal with `rfl` afterwards | `simp Even` | — |
| `fun_induction ack`, `fun_cases f` | functional induction | nested `induction`, or `cases` on each argument | — |
| `where`, `let rec` | local recursive functions | top-level functions | — |
| `termination_by`, `decreasing_by` | — | `decreasing {x, y}`; the default proof handles the book's obligations | — |
| `simp [h₂]` on `if x > 0 then … else …` with `h₂ : x > 0` | `simp` does not rewrite the condition of an `if` | a local lemma `IfPos` | M17 |
| `simp [reverse_mk_symm]` on `(xs ++ mk_symm ys).reverse` | like `rewrite`, `simp` matches by unfolding: it unfolds `MkSymm(ys)` to apply `ReverseAppend` inside it | `rewrite` | — |
| `intros`, `rename_i`, `unhygienic` | names for hypotheses that `intro` introduces without names | name them in `intro` | M14 |
| `generalize`, `split`, `funext`, `simp at *`, `simp [-h]`, `simp +arith`, `+contextual` | tactics and options | `cases` on the term, local lemmas, `omega` | M14, M17 |
| `first \| t1 \| t2`, `any_goals`, `repeat` | — | `try { t1 } else { t2 }`, `all`, `for` | — |
| `conv => lhs; arg 2; rw [h]` | `conv` | `rewrite` with the rule's arguments given | long term |
| `def double := x + x` with `variable (x : Nat)` | a `var` used only in a body is an error | `Double(x Nat)` | — |
| `Tuple`, `swap_sum` (`Subtype`, `Sum`) | library | left out | M15 |
| `{ p with y := 3 }`, `{ p, q with x := 6 }` | structure updates | copy the fields | long term |
| `deriving Repr` | — | `#eval` prints any value | — |
| `instance [Inhabited α] [Inhabited β] : Inhabited (α × β)` | **bug**: `[A, B Inhabited]`, with several names, does not give each its instance: `B` gets the type `Inhabited[A]` | `[A Inhabited, B Inhabited]` | — |
| `(default : Nat × Bool)` | **bug**: a conversion through an instantiated generic type, `Prod[Nat, Bool](e)` or `List[Nat](Nil)`, is taken for an application: "is not a function" | a function with the result type | — |
| `default` as a member name | `default` is a keyword | `Default` | — |
| `CoeSort`, `CoeFun`, `CoeDep`, `Coe Bool Prop` | coercions are inserted only by conversions | `S.carrier`, `f.mor` | — |
| `outParam`, `@[default_instance]`, `priority`, `local`/`scoped` instances, `ToString`, `OfNat` for user types, `Float` | — | left out; a named instance passed by key stands for a local one | — |
| `rw [e.left]` with `e.left : p₁.1 = p₂.2` | **bug**: `rewrite` with a rule whose left side is a projection, as `p1.snd`, also matches the same projection of another value, `p2.snd`; the goal is wrong, and a finished proof is ill-typed, which the kernel rejects | chain the equations with `Trans` | — |
| `{ refl := eqv.refl, symm := eqv.symm, … }` with `symm : ∀ {a b}, …` | a theorem with implicit parameters, given where a type with implicit binders is expected, is not instantiated to it | eta-expand: `func[x, y T](h …) { EqvSymm(h) }` | — |
| `funext fun a => …` with a function literal in a statement | a function literal in a header context must be parenthesized (spec §5.12) | `(func(x A) { … }) == …` | — |
| `open Classical` for `if` on any proposition | `std/classical` has no `Decidable` instance for every proposition | a local instance of priority 0 | M15 |
