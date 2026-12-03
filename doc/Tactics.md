# Goproof Tactics

This document describes how the tactics of Goproof work: the proof state, how each tactic builds its part of the proof term, and the algorithms of the automation, `simp`, `decide`, `omega`, `ring`, `linarith`, `auto`, and `saturate`. The user's view of the tactics is in [Language_Specification.md](Language_Specification.md) §7 ("spec"). The tactics are part of the elaborator, described in [Elaborator.md](Elaborator.md), and the kernel, which checks their proofs, in [Kernel.md](Kernel.md).

## 1. Principles

A tactic proof is a program that builds a proof term. The tactics run in the elaborator, which is not trusted: the term they build is checked by the kernel like any other. So a tactic may use any heuristic, search, or outside computation, as long as it ends with a term. A bug in a tactic can make a proof fail, never make a false statement provable.

Three rules follow:

- **Every step is a term.** A tactic assigns its goal a term, which may contain new goals. No tactic adds declarations or axioms of its own.
- **No axioms for automation.** `simp`, `decide`, `omega`, `ring`, and `linarith` build proofs from the prelude's lemmas and from computation, so a theorem proved by them depends on no axiom (§7). The one exception is `simp` in the body of a function literal, which needs `Funext`, and so `Quot.Sound`.
- **The library is in the prelude.** The lemmas that tactics put into proofs, as `OfDecideEqTrue`, the congruence lemmas of `simp`, and the reflected arithmetic of `omega`, are in `std/prelude`, which every package sees.

The tactics are about 6,500 lines of Go, in `elab/tactic*.go`, `omega_search.go`, and `simp_linear.go`, and about 2,200 lines of Goproof in the prelude (`simp.gp`, `omega.gp`, `decidable.gp`, `algebra.gp`, `ring.gp`, `linarith.gp`).

| File | Contents |
|:---|:---|
| `tactic.go` | the proof state, the tactic dispatcher, goal display |
| `tactic_basic.go` | `intro`, `apply`, `assumption`, `exfalso`, `show`, `rfl`, `revert`, local definitions |
| `tactic_ctor.go` | snapshots, `constructor`, `left`, `right`, `exists`, `contradiction` |
| `tactic_comb.go` | `{ }`, `try`, `for`, `all` |
| `tactic_rewrite.go`, `tactic_unfold.go` | `rewrite`, `unfold` |
| `tactic_cases.go`, `tactic_induction.go` | `cases`, `if`, destructuring, `induction` |
| `tactic_calc.go` | `calc` |
| `tactic_decide.go`, `tactic_simp.go`, `simp_ctor.go`, `simpset.go` | `decide`, `simp` and its rule sets |
| `tactic_omega.go`, `omega_search.go`, `tactic_auto.go`, `tactic_saturate.go` | `omega` and its search, `auto`, `saturate` |
| `simp_linear.go` | the normal form of sums in `simp` |
| `tactic_ring.go`, `tactic_linarith.go` | `ring` and `linarith` |

## 2. The proof state

The proof state is a list of *goals*. A goal is a metavariable of the elaborator (Elaborator.md §7), marked so that only tactics assign it, together with its local context: a list of named locals.

```go
// tactic.go
type goal struct {
	mv    *kernel.Expr // its metavariable
	scope []binding    // its local context, with names
}

type proofState struct {
	goals []*goal
}
```

- **Start.** `proof` makes one goal: the statement of the theorem, or the expected type of `proof { … }`, in the current scope.
- **Steps.** `tactics` runs the tactics in order. Each works on the main goal, `goals[0]`. A tactic run with no goals left is an error.
- **End.** Goals left at the end of a block are an error, listing them. Otherwise the first goal's metavariable, instantiated, is the proof term.

**Assigning a goal.** A tactic changes the state in one of three ways:

- **Close** the goal with a complete term: `exact e`, `rfl`, `assumption`.
- **Replace** it by new goals, assigning it a term that contains them: `apply f` assigns `f(?a, ?b)`, and `?a`, `?b` become goals.
- **Add locals**, as `intro`, `cases`, and local definitions do. The new goal lives in a larger context, so the old goal is assigned `λ(x). ?new` by a *delayed assignment*: it is made only when `?new` is complete, since only then can the body be abstracted over `x` (`delay` in `elab/meta.go`).

![A small proof: the goals after each tactic, and the term they build.](figures/tactic_proof.svg)

**Failure.** A tactic that fails reports an error with the goals as notes (`tfail`), and abandons the declaration with `panic(bailout{})`.

**Snapshots.** A `snapshot` saves the goals, a mark of the metavariable assignments, the count of diagnostics, the pending elaboration, and the instance problems. `attempt(st, f)` runs `f`, and restores the snapshot if `f` fails or reports an error. The combinators and the automation are built on it.

## 3. Basic tactics

Each tactic is listed with the term it assigns. `?g` is the main goal, and `?n` the new one.

| Tactic | Assigns `?g` | New goals |
|:---|:---|:---|
| `exact e` | `e`, elaborated at the target | none |
| `intro x` | `λ(x). ?n`, delayed | the body, with `x` in context |
| `apply f` | `f(?a1, …, ?ak)`, after unifying the result | the explicit `?ai` left open, then the holes `_` of `f` |
| `rfl` | `Eq.Refl(a)`, or `IffRefl(a)` | none |
| `assumption` | a hypothesis `h` | none |
| `exfalso` | `False.Rec(?n)` | `False` |
| `show P` | `?n`, of type `P` | `P` |
| `constructor` | `C(?a1, …)`, as `apply` | the fields |
| `left`, `right` | the first or second constructor, as `apply` | its fields |
| `exists w` | `Exists.Intro(w, ?n)` | the body at `w` |
| `contradiction` | `False.Rec(p)`, or `T.NoConfusion(h)` | none |
| `revert x` | `?n(x)` | `Π(x). target` |
| `clear h` | `?n`, whose context does not show `h` | the goal |
| `rename x as y` | as `revert x` then `intro y` | the goal, with `y` for `x` |
| `specialize h(a)` | `(λ(h'). ?n)(h(a))` | the goal, with `h` replaced |
| `generalize e == x as h` | `(λ(x, h). ?n)(e, Eq.Refl(e))` | the target with `x` for `e` |
| `subst h` | `Eq.Rec(motive, λ(deps). ?n, x, h)(deps)` | the goal with `e` for `x` |
| `injection h` | `T.NoConfusion(target, a, b, h, ?n)` | `a1 == b1 -> … -> target`, introduced |
| `funext x` | `Funext(f, g, λ(x). ?n)` | `f(x) == g(x)` |
| `x := e` | `(λ(x). ?n)(e)`, or a `let` | the goal, with `x` in context |
| `trace` | nothing | none |
| `sorry` | `SorryAx(target)` | none |

Notes:

- **`intro`** unfolds the target to a `Π` if it is not one, so `!P` introduces a proof of `P`. A pattern `{x, y}` introduces a local, then destructures it. A name already in scope gets primes (`freshName`).
- **`apply`** adds arguments one by one, as metavariables, until the type of `f(?a1, …)` unifies with the target. Implicit arguments it cannot determine are an error; explicit ones become goals, in order.
- **`constructor`** tries each constructor of the target's type, with `attempt`, and takes the first that applies.
- **`contradiction`** looks through the hypotheses, last first, for `False`; a `!P` with a proof of `P` in context; `a != a`; or an equation of two different constructors, which `T.NoConfusion` refutes. A numeral counts as `Zero` or `Succ`.
- **Local definitions** of proofs add a hypothesis whose value is forgotten; other terms add a `let`. Several names with one value destructure it, as `cases` does; a local of the context is destructured in place, and leaves it. With `...`, `restPattern` (`rest.go`) builds one nested pattern from the value's type: the names along its `&&` and `exists`, then fresh names for every part of the rest, so a single `splitGoal` takes it apart.
- **`clear`** only hides: the goal's metavariable keeps the locals in its context, and nothing in the context or the target may mention them (`tactic_context.go`). `specialize` hides the old hypothesis the same way, through `replaceHyp`.
- **`rename`** reverts the local and what depends on it (`revertLocals`), then introduces them again, so that terms show the new name.
- **`generalize`** replaces the occurrences of `e` in the target that are equal to it as terms (`replaceTerm`), and checks the result with the kernel.
- **`subst`** (`tactic_equations.go`) follows the case tree's solution of equations (Elaborator.md §10.2). For `h : e == x`, the motive is `λ(b, h'). Π(deps). target`, with `b` for `x` and `h'` for `h`, where `deps` are the hypotheses that depend on `x` or `h`; for `h : x == e`, it is `λ(b). R(b) -> R(x)`, started from the identity, and the goal may not mention `h`.
- **`injection`** applies `T.NoConfusion` to the target. For the same constructor, its type unfolds to `(a1 == b1 -> … -> target) -> target`, so the new goal is the function's domain, and the equations are introduced from it; trivial ones are hidden. For different constructors, it is the target itself, which closes the goal.
- **`funext`** uses the prelude's `Funext`, and β-reduces `f(x)` and `g(x)` when `f` or `g` is a function literal.
- **`trace`** adds a note with the goals (`diag.List.Notef`); with no goals, it is the one tactic that may still run.

## 4. Rewriting and unfolding

### 4.1 rewrite

`rewrite h` replaces the left side of an equation `a == b` by its right side, in the target or in hypotheses (`tactic_rewrite.go`).

1. **The rule.** The term `h` is elaborated, and its parameters become metavariables, so that a lemma like `AddComm(m, n)` can be used without arguments. An equivalence `p <-> q` becomes the equation `p == q` through the axiom `Propext`, which must be in the environment. With `<-`, the equation is reversed.
2. **The match** (`abstractRule`). The subterms of the target are searched, outermost first, for one with the head of `a`, the same number of arguments, and arguments that unify with `a`'s (`matchKeyed`). Matching unifies in reducible mode (`match`, `unifier.reducible`): definitions do not unfold, except class members at known instances (`unfoldMember`) and one leaf equation of a structurally recursive function applied to a term without metavariables whose arguments select it (`equationStep`). A projection's value is matched too. A candidate that would leave a problem postponed is rejected, and the search goes on. The first match fills in the rule's parameters.
3. **The motive.** Every occurrence of the matched `a` is replaced by a new variable `x`, giving the motive `λ(x). target[a := x]`.
4. **The proof.** The new goal is `motive(b)`. The old goal is assigned the *transport* `Eq.Rec(motive', ?n, Eq.Symm(h))`, which turns a proof of `motive(b)` into a proof of `motive(a)`.
5. **rfl.** At the end, `rewrite` tries `rfl` on the new goal.

At a hypothesis `h2`, the transport goes the other way: a new hypothesis of the same name, `motive(b)`, is proved from `h2` and replaces it.

### 4.3 Locations

`rewrite`, `unfold`, and `simp` run at their locations through `atLocations` (`tactic.go`): the target without `at`, the named hypotheses and `|-` in order, failing at the first that fails. `at *` tries every visible hypothesis, but those named as rules, then the target, each with `attempt`, keeps those that succeed, and fails only if none did.

### 4.2 unfold

`unfold f` (`tactic_unfold.go`) depends on how `f` is defined:

- **Not recursive.** The constant is replaced by its definition, β-reduced where it is applied (`deltaBeta`). The new goal is definitionally equal to the old one, so the goal is simply replaced.
- **Recursive.** The kernel definition is a term over `BRecOn` or `WellFounded.Fix`, which would be unreadable. So `unfold` rewrites with the equation theorems instead (Elaborator.md §10.4): each leaf equation `f.EqN` as often as it matches, or else the unfolding equation `f.Unfold`, which is applied once, since the calls it exposes match it too.

## 5. Case analysis and induction

**cases** (`tactic_cases.go`). `cases e` is a `switch` on `e` whose cases are goals. It builds one switch clause per constructor, from the case block or from the constructors' field names, and compiles it with the case tree of `switch` (`splitGoal`). So it inherits all of pattern matching: impossible constructors are left out, index equations are solved, and dependent hypotheses are generalized. Each case's body is a new goal, in the context of the pattern's locals. The old goal is assigned the `CasesOn` term. A term `e` that is not a variable is generalized first. Destructuring, in `intro` patterns and local definitions, is a one-case `cases`.

**if** (`ifTactic`). `if h := c { … } else { … }` resolves `Decidable[c]` and runs `cases` on the instance, with a case block of `IsTrue(h)` and `IsFalse(h)` whose bodies are the two branches; an `else if` is the body of the second. Each branch must close its goal, and one that does not is reported as a branch of `if`, not as a case.

**induction** (`tactic_induction.go`). `induction x` uses the eliminator `T.Rec` directly, so that each case gets induction hypotheses:

1. **Generalize.** The indices of `x`'s type must be distinct variables. They, `x`, the hypotheses that depend on them, and the names after `generalizing` are reverted into the target: `Π(reverted). target`.
2. **Motive.** The motive is `λ(indices, x). Π(reverted). target`.
3. **Cases.** For each constructor, a goal whose context has the fields, then the induction hypotheses, one per recursive field, then the reverted hypotheses introduced again under their names.
4. **Term.** The old goal is assigned `T.Rec(motive, minor₁, …, indices, x)` applied to the reverted locals, where each minor premise is the λ of its case's goal.

For a mutual group, the motives of the other types are trivial: `PUnit`, or `True` in `Prop`.

**induction using** (`inductionUsing`). `induction x using r` elaborates `r`, opens the parameters left in its type as metavariables, and requires the result to be `?motive(?x)`: `?motive` an unassigned metavariable, which may be an implicit argument that elaborating `r` inserted, and `?x` one of the opened parameters. It assigns `?x := x` and unifies `?motive` with `λ(x). Π(reverted). target`. The other explicit parameters are the cases, named after them; their types, β-reduced, are the goals, through the same code as `induction`'s cases (`inductionCases`).

**Case blocks.** With a case block, each clause names its constructor and its new locals, and its tactics must close its goal. Without one, the goals are left in constructor order.

## 6. calc and the combinators

**calc** (`tactic_calc.go`). Each step `a R b : p` is elaborated as a relation with a proof. `_` on the left is the previous right side. Two steps `r(a, b)` and `s(b, c)` chain through an instance of `Trans[A, r, s, ?t]`, resolved at once with `?t` as an output (`resolveNow`), which gives `Trans.trans(inst, p1, p2) : t(a, c)`. On `Nat`, `a <= b` is `Nat.Ble(a, b) == true`, so `calc` recognizes that shape as `<=` or `<`. The final relation must unify with the target.

**Combinators** (`tactic_comb.go`):

- **`{ … }`** runs the block on a state with the main goal alone, which it must close.
- **`try { t1 } else { t2 }`** runs `t1` with `attempt`; if it fails, the state is restored and `t2` runs.
- **`for { … }`** runs the block with `attempt` until it fails, or leaves the goals and the assignments unchanged, at most 1,000 times.
- **`all { … }`** runs the block on each goal alone, and collects the goals they leave.

## 7. Automation

### 7.1 decide

`decide` (`tactic_decide.go`) proves a closed decidable proposition `P`:

1. Resolve an instance `inst` of `Decidable[P]`.
2. Reduce `decide(P, inst)` with the kernel's `whnf`.
3. If it is `true`, close the goal with `OfDecideEqTrue(P, inst, Eq.Refl(true))`. The kernel checks that term by evaluating `decide(P, inst)` again, so the elaborator's evaluation is not trusted.

If it reduces to `false`, `P` is false. If it does not reduce, the message says why: `P` mentions locals, or the evaluation stops at an axiom or an opaque term.

### 7.2 simp

`simp` (`tactic_simp.go`) rewrites the target to a simpler form, to a fixed point, and proves the result equivalent. It needs no axiom: terms are rewritten with `==` proofs, combined by `CongrArg`, and propositions with `<->` proofs, combined by the prelude's congruence lemmas, as `AndCongr` and `ImpCongr` (`simp.gp`).

![How simp rewrites a proposition.](figures/simp.svg)

**Rules.** The rules come from the default `simp` set, unless `only` is given: the `@simp` theorems of the package, its imports, and the prelude (`simpset.go`). The listed names add more: theorems, hypotheses, and definitions, which are unfolded as rules of their own. Rules are indexed by the head of their left side (`ruleKey`). The statement of a rule, under its parameters, is:

| Statement | Used as |
|:---|:---|
| `a == b` | rewrite term `a` to `b` |
| `p <-> q` | rewrite proposition `p` to `q` |
| `!p` | `p <-> False`, by `IffFalseIntro` |
| `p`, another proposition | `p <-> True`, by `IffTrueIntro` |

**Propositions** (`prop`). A proposition is simplified inside first (`propCongr`): the operands of `&&`, `||`, `!`, `->`, `<->`, each with its congruence lemma, and the two sides of `==`, as terms. Then its head is rewritten by an `<->` or `==` rule, as long as one applies, simplifying inside again after each step; an equation between constructors counts as a rule (`ctorEq`). Different constructors give `False`, by `IffFalseIntro` and `T.NoConfusion`. The same constructor gives the conjunction of its fields' equations, proofs skipped: `T.NoConfusion` proves one direction, and a chain of `CongrArg` steps the other; where later proofs depend on a field, its step is an `Eq.Rec` that casts them along the equation (`recArg`). A field that is not a proof, with a type that depends on an earlier one, would need `HEq`, so such a constructor is left alone. Last, a closed decidable proposition is decided to `True` or `False` (`decided`).

**Terms** (`term`). A term is simplified bottom-up (`congr`): the arguments of an application that are not types, proofs, instance arguments, or arguments that later types depend on. Then closed arithmetic on `Nat` literals is computed (`ground`), and the head is rewritten by `==` rules to a fixed point. Results are memoized per term.

**Applying a rule** (`rewriteTop`):

1. Instantiate the rule with fresh metavariables for its parameters.
2. Match its left side against the term, head first, in reducible mode, as `rewrite` does (`matchKeyed`).
3. **Discharge** the hypotheses that the match left open: by a hypothesis in scope, or by `simp` itself, to a depth of 2.
4. **Permutations.** If the rule only permutes its parameters, as `AddComm`, apply it only when the result is smaller in a fixed order of terms (`termLess`: by size, then by printing). This keeps `simp` from looping on commutativity.
5. Skip the rule if a metavariable remains or nothing changes; otherwise count a step. After 5,000 steps, `simp` fails.

**The result.** `prop(target)` gives `q` and a proof `h : target <-> q`. If `q` is `True`, the goal is closed by `h.mpr(True.Intro)`; if `q` is `a == a`, by `h.mpr(Eq.Refl(a))`. Otherwise the goal becomes `q`, assigned `h.mpr(?n)`. If nothing changed, `simp` fails.

**At a hypothesis.** `simp at h` simplifies the type of `h` to `q`, and replaces `h` by `h'.mp(h) : q`. If `q` is `False`, the goal is closed.

**Binders.** Propositions under `forall` and `exists` are rewritten without an axiom: `prop` makes the bound variable a fresh local `x`, simplifies the body to `q(x)` with a proof `h(x) : p(x) <-> q(x)`, and abstracts `x` again, giving `ForallCongr(func(x) { h(x) })` or `ExistsCongr(…)`. In an implication `p -> q`, the simplified antecedent `p'` is a local while `q` is simplified, so that conditional rules in `q` can discharge their hypotheses with it (`ImpCongrCtx`). Rules for quantifiers whose body became trivial, as `ExistsFalse` and `ForallTrue`, are `@simp` lemmas of the prelude. Terms under a function literal are rewritten the same way, with an `==` proof combined by `Funext`, so such a proof depends on `Quot.Sound`; a `simp` that rewrites no function literal does not. The memo of results is keyed per binder context, since a result may mention the bound local. Types of binders are not rewritten, and nor are dependent bodies whose type would change.

**`simp *`** adds the hypotheses in scope as rules, as a listed hypothesis is: an equation, an `<->`, a negation, or another proposition. At a location `h`, the rule from `h` itself is left out.

**`simp?`** records the rules that rewrote something, including those used inside discharges, by the name of their declaration or hypothesis. A definition unfolded by its equations is recorded once, by its name. The built-in steps, as the congruences, ground arithmetic, decisions, `ctorEq`, binders, and the linear normal form, need no name. The note prints `simp only` with the names, the declarations first, in the order of first use, then the hypotheses, and the location of the call; names are printed as the user can write them at that point (qualified by an import name if needed).

**Linear arithmetic** (`simp_linear.go`). When no rule applies at the head of a term of type `Nat` or `Int` headed by `+`, `-`, `*`, or negation, the term is reified as `omega` reifies its facts (§7.3), and rebuilt in a normal form: the atoms in the order of `termLess`, each with its coefficient, then the constant. The proof is `Term.NormEq(t, u, xs, Eq.Refl(true))`: the kernel computes `t.Linear().Same(u.Linear())`, which compares the combinations up to trailing zero coefficients, and `t.Denote(xs)` is the user's term definitionally. On `Nat`, the terms are read under `Int.OfNat`, and `OfNatInj` brings the equation back; a subtraction is an atom. Permutation rules, as `AddComm`, leave such terms to the normal form, so that the two orders do not undo each other. A comparison `a == b`, `a <= b`, or `a < b` whose sides share terms of the same sign becomes one without them, `x + 3 < y + 3` to `x < y`; its equivalence is proved by `omega`, one direction from the other.

### 7.3 omega

`omega` (`tactic_omega.go`) proves goals of linear arithmetic over `Nat` and `Int` by *reflection*: the search runs in Go, and the kernel checks only a certificate, by computation.

![How omega proves a goal by reflection.](figures/omega.svg)

**Facts.** The goal is refuted from its hypotheses and its negation:

1. If the target is not `False`, it must be decidable. A local `np : !target` is added to the facts, and the proof will be `ByContra(target, inst, λ(np). …)`.
2. **Reading** (`read`). Each proposition is read as facts of the form `NonNeg(t)`, `t >= 0`, over terms `t`:
   - `a <= b` and `a < b` on `Int` become `b - a >= 0` and `b - a - 1 >= 0`; on `Nat`, the same after casting to `Int`;
   - `a == b` becomes two facts; `a != b` a disjunction, split later;
   - `&&` gives both sides; `||` a disjunction; `!` is pushed inward through the prelude's lemmas (`NotAndOr`, `NotOrAnd`, …); `->` becomes `!p || q`.
3. **Terms** (`reify`). Expressions become the prelude's `Term`s over *atoms*: `+`, `-`, unary `-`, and multiplication by a literal are kept; any other subterm is an atom, indexed in a list `xs`. Natural numbers are cast to `Int`: `+`, `*` by a literal, and `Succ` are kept, and other subterms become atoms `Int.OfNat(x)`, with the side fact `NonNeg(Int.OfNat(x))`. Truncated subtraction `m - n` is an atom with the side fact `NatSubCases`: `n <= m` and it is `m - n` over `Int`, or `m < n` and it is `0`; the disjunction is split later. `x / k` and `x % k` by a positive literal are atoms with the side fact `NatDivMod`: `x == k·(x / k) + x % k` and `x % k < k`. Side facts are read only in the cases that use their atom.

**Search** (`omega_search.go`): the Omega test. The facts are linear: `c + Σ cᵢ·xᵢ >= 0`. Every new fact is *tightened*: divided by the gcd of its coefficients, with the constant rounded down (`Tight`); of facts with the same coefficients only the strongest is kept. Each round:

- **Contradictions.** A fact with no atoms and a negative constant, or two opposite facts whose constants add up to a negative number (`Comb` of both), refutes the others. Tightening an equality whose gcd does not divide its constant leads here, which refutes `2*a + 2 == 2*b + 1`.
- **Equalities**, pairs of opposite facts, are solved exactly. An atom with coefficient ±1 is substituted into the other facts, by `Comb` with the side of the equality of the right sign, and the equality is dropped. If no coefficient is ±1, Pugh's modular step adds a variable `σ`, defined as a linear form of the others, such that the equality minus `m` times `σ`'s definition has a coefficient ±1, with `m` one more than the least coefficient; the coefficients shrink, so it ends.
- **Elimination.** Otherwise Fourier–Motzkin eliminates the atom with the fewest new facts, preferring one whose elimination is exact: in each pair of facts with opposite signs, one coefficient is ±1. Each such pair is combined to cancel it (`Comb`).
- **Shadows.** If no elimination is exact, the real shadow is tried first. If it does not refute the facts, the search splits on the variable and side, lower or upper bounds, with the fewest grey shadows: for each bound `L = b·x + … >= 0` in turn, with `a` the largest coefficient on the other side and `k = ⌊(a·b - a - b) / a⌋`, either `L >= k + 1`, or `L == i` for an `i` from 0 to `k`, by `k + 1` splits. When every bound is strengthened, the real shadow is the dark shadow; each `L == i` is a grey shadow, an equality solved as above. A split, on `t >= 0` or its negation `-t - 1 >= 0`, is a step `Split(c, cs, n)`: the next `n` steps refute the first case, and the rest the second.

The search fails when the facts have an integer solution, or after 50,000 facts. The variables that the modular step adds never reach the certificate: each fact also carries the form the kernel computes over the atoms, and substituting the added variables by their definitions maps one to the other, so the facts that define them are `0 >= 0` for the kernel (`Comb(i, i, 0, 0)`). `FuzzOmega` compares the search with brute force on problems in a box, and replays each certificate as `Check` does.

**Closed atoms.** A closed subterm that is not a literal, as `List.Nil.Length()`, is reduced by the kernel (`TypeChecker.ReduceBounded`) within 20,000 steps; if it reduces to a literal, it is read as one, and the kernel reduces it again when it checks the proof.

**Case splits.** If the facts alone are not contradictory, the first disjunction is split: each side is added as a fact, and refuted on its own, with its own side facts. The proof combines them with `OrElim`.

**The certificate.** The steps found, as a list of `Step.Comb(i, j, a, b)`, `Step.Tight(i, g, c, cs)`, and `Step.Split(c, cs, n)`, become a term. The proof of `False` is:

```go
CheckSound(fuel, steps, facts, xs, Eq.Refl(true), holds)
```

- `facts` is the list of the facts' linear forms, `Linear()` of each `Term`;
- `xs` is the list of the atoms, the user's expressions;
- `holds` proves that each fact holds, from the hypotheses, through `LinearFact`, since `t.Denote(xs)` is the user's expression definitionally;
- `Eq.Refl(true)` proves `Check(fuel, facts, steps) == true`, which the kernel computes: it replays each step on the facts, and checks that each case ends with a fact with no atoms and a negative constant. `fuel`, one more than the number of steps, bounds the recursion, which follows the splits.

`CheckSound` (`omega.gp`) proves, once and for all, that a certificate accepted by `Check` refutes any facts that hold. So the size of the proof does not grow with the reasoning, and the kernel checks the certificate by evaluation.

**Other uses.** `omegaProve` runs the same core without a proof state. The default proof of `decreasing` obligations uses it, with `x % y < y` added for remainders by a variable that `omega` proves positive.

### 7.4 auto

`auto` (`tactic_auto.go`) is a depth-first search with backtracking, to a depth of 5. At each goal it tries, in order:

1. **Closing steps**, each with `attempt`: `assumption`, `rfl`, `contradiction`, and, on a target `a == b` or `a != b`, `Eq.Symm` or `NeSymm` applied and closed by `assumption` (`assumptionSymm`).
2. **`intro`**, if the target is a function type, then search on.
3. **`decide`**, if the target has no locals; then **`omega`**.
4. **By the target's shape**: `constructor` on `&&`, `<->`, and `True`; `left`, then `right`, on `||`.
5. **Destructuring** a hypothesis of type `&&` or `exists`, once per hypothesis on a path.
6. **Applying** a hypothesis of function type, last first, then each lemma listed after `auto`, with fresh levels.

A step that leaves goals succeeds only if each of them is solved at a smaller depth. If no step succeeds, the proof state is restored, and `auto` fails without changing it.

Then:

- **Options.** `auto(depth: n)` sets the depth, a literal from 1 to 20; the parser rejects unknown keys.
- **Hints.** The `@auto` theorems of the package and of its imports, and the constructors of `@auto` inductive types (`Package.Autos`, kept in views as `@simp` theorems are, and in `proofKey`), are applied after the listed lemmas.
- **`simp`** is the last step, with the default set, kept only if it closes the goal.
- **A failure cache.** A goal that failed at depth `d` fails at once at every depth up to `d` (`goalKey`: its context and target printed with the locals renamed by position, so that goals equal up to the names of locals share it). The cache lives for one call; with `-v`, the notes say `failed before`.

![The search of auto on a small goal.](figures/auto.svg)

### 7.5 ring

`ring` (`tactic_ring.go`) proves `a == b` in a commutative semiring or ring by reflection, as `omega` does:

- **Classes** (`algebra.gp`). The prelude's `CommSemiring[R]`, for `R` in `Type`, embeds `Add`, `Mul`, `OfNat`, and `Pow`, with the laws of a commutative semiring as members; numerals are sums of ones (`OfNatSucc`), and powers products (`PowZero`, `PowSucc`). `CommRing[R]` adds `Neg`, `Sub`, `AddNeg`, and `SubEq`. `Nat` and `Int` have instances in the prelude, so that `ring` works on what users write; `std/algebra` derives its `Semiring` and `Ring` from them.
- **Reification.** Both sides become `RingExpr`s over atoms: `+`, `*`, numerals, `^` by a `Nat` literal, and in a ring `-` and negation; on `Nat`, the kernel's functions and `Succ`. Other subterms are atoms, in a list `xs`; on `Nat`, a subtraction is an atom. `DenoteS(e, xs)` (semiring) and `DenoteR(e, xs)` (ring) are the user's terms definitionally.
- **Normal form** (`ring.gp`). `Norm` gives a polynomial: a list of monomials `Mono{c, vs}`, a natural coefficient and the sorted indices of its atoms, sorted by `VarsLt`, with no zero coefficients. `AddPoly` merges sorted polynomials in one pass (`Merge`, structural recursion on the first with the merge of its tail as a function), `MulPoly` sums the products by each monomial, and `PowPoly` multiplies. Comparisons are Boolean functions of the kernel (`Nat.Beq`, `Nat.Ble`), which it computes on literals. `NormD` proves `PolyD(Norm(e), xs) == DenoteS(e, xs)` from the laws, and `RingCheckSound` turns `RingCheck(a, b) == true`, `PolyBeq` of the normal forms, into `DenoteS(a, xs) == DenoteS(b, xs)`.
- **Rings.** An expression is a pair `PolyPair{p, n}`, read as `p - n` (`NormPair`): negation swaps them, and `(p1 - n1)(p2 - n2)` is `(p1p2 + n1n2) - (p1n2 + n1p2)`. `RingCheckR(a, b)` compares `p(a) + n(b)` with `p(b) + n(a)`, which is complete, since polynomials with natural coefficients are equal exactly when they are as integer ones, and `RingCheckRSound` concludes by `SubOfAddEq`. So the normalizer needs no integer coefficients.
- **In Go**, the sides are first compared as polynomials with integer coefficients; if they differ, the failure shows both, as sums of monomials over the user's atoms. Otherwise the proof is `RingCheckSound[R, inst](a, b, xs, Eq.Refl(true))`, or `RingCheckRSound`, and the kernel computes the normal forms again.
- **Cost.** The kernel's computation dominates: an identity with 56 monomials, `(a + b + c + d + e + f)^3` expanded, takes about a second.

### 7.6 linarith

`linarith` (`tactic_linarith.go`) refutes linear facts over an ordered field: a type with an instance of the prelude's `LinearOrderedField`, found from the target or the first hypothesis that compares.

- **Facts.** Each fact is `0 <= e` or `0 < e`, with its proof by a lemma of `linarith.gp`: `a <= b` gives `0 <= b - a` (`SubNonneg`), `a < b` gives `0 < b - a` (`SubPos`), `a == b` both `0 <= b - a` and `0 <= a - b`, and `!(a < b)` and `!(a <= b)` the comparisons `LeOfNotLt` and `LtOfNotLe` give. `e` is read as a linear form with integer coefficients over atoms, with `omega`'s `olin`: `+`, `-`, negation, products by numerals. A quotient `e / k` by a positive numeral is an atom `y`, with the facts of `k * y == e` (`NumMulDiv`). Atoms with the same head that are equal by definition are one.
- **Target.** `a < b` is `LtByContra(a, b, λ(h: b <= a). …)`, `a <= b` `LeByContra`, `a == b` `EqByContra` with two refutations, and `False` a refutation. `LeOrLt(a, b)`, `a <= b || b < a`, a law of the class, makes this constructive.
- **Search.** Fourier–Motzkin elimination without tightening, as `omega`'s, choosing the atom with the fewest new facts; each fact keeps its multipliers of the original ones, non-negative, and whether it is strict. It ends at a fact with no atoms whose constant `c` is negative, or zero if it is strict; it fails after 2,000 facts, or when no atom is left.
- **Proof.** With multipliers `m_i`, the sum `S = m_1*e_1 + (m_2*e_2 + …)` is non-negative, or positive, by `NumMulNonneg`, `NumMulPos`, `AddNonneg`, `AddPosNonneg`, and `AddNonnegPos`; `ring` proves `S == c`; and `NotNonnegNeg`, `NotPosNeg`, or `LtIrrefl` refutes `0 <= c` or `0 < c`. So no reflection of the field's arithmetic is needed beyond `ring`'s.

### 7.7 saturate

`saturate` (`tactic_saturate.go`) reasons forward, as the diagrammatic inferences of System E do, and proves the target from what it derives:

- **State.** A `satRun` holds the facts of one case: proofs with their propositions, deduplicated by the printed proposition and indexed by head constant (`byHead`), and the disjunctions among them. `add` takes conjunctions apart after `whnf` and adds the symmetric forms of `==` and `!=` (`symmFact`, shared with the holes of `...`). A case split or an introduced hypothesis works on a `clone`. What all cases share, the rules, the budget of unifications, and the counts for `-v`, is in `satShared`.
- **Rules.** The `@forward` theorems and axioms (`Package.Forwards`, in views and in `proofKey` as `@auto` hints are), the listed lemmas, and the hypotheses of function type. `open` applies a rule to fresh metavariables for every parameter of its type as written, with fresh level metavariables.
- **Firing.** `fire` matches the premises, in order, against the facts with the head of each, by `unify`, undoing (`mark`, `undo`) after each candidate: a backtracking join. A premise that is an equation, an inequation, or a comparison may also be left for `complete`. That gives each parameter still open the locals of its type (`localsOf`), then proves the premises left (`discharge`): `rfl`, `linarith` over the comparisons among the facts (cached by target and the number of facts), or for `a != b` a refutation of `a == b` in a nested case with two rounds and no further refutations. The conclusion, closed, is added with its proof.
- **Rounds** go on until no fact is new, or a bound: 2000 facts, 16 rounds, 200000 unifications.
- **The target** (`prove`): a fact; `&&` by parts (`And.Mk`); a negation or implication under its hypothesis (`under`, which pushes the local so that metavariables may refer to it, and abstracts it); `||` by a side; `False` by a fact and its negation, or `linarith`; `rfl`; a comparison by `linarith`; else `cases`, which splits on a disjunction among the facts not split on the path, saturates each case, and combines them with `Or.Rec`.
- **Holes of `...`** that no hypothesis proves go to `saturateProve`, at the default depth, in an `attempt`.
- **Failure.** The notes list the derived facts, and with `-v` the facts each rule gave.

## 8. Errors and messages

- **Failing tactics** report the goals at the failure as notes, one hypothesis per line, then the target after `|-` (spec §7.1). Several goals are numbered.
- **Unsolved goals** are reported at the closing `}` of the block.
- **Every error inside a tactic**, as a type mismatch in `exact e`, shows the goals the tactic ran on: `tactic` adds them, when it ends, to its errors that have none (`noteTacticGoals`). Inner tactics come first, so the innermost goals are shown.
- **Automation** says what it tried: `simp made no progress`; `decide: … is false`, or why it does not evaluate; `omega could not prove the goal from the facts: …`, with the linear facts over the atoms; `auto could not prove the goal (depth 5)`. With `-v` (`Config.Verbose`), the failures of `auto`, `simp`, and `omega` have notes (`tfailNotes`): `auto`'s steps at each depth, `simp`'s rewrites, the first and last ten, and `omega`'s case splits and facts, at most 50.
- **Backtracking** discards the errors of failed attempts: `attempt` truncates the diagnostics to the snapshot.

## 9. Testing

- **Golden tests** in `elab/testdata`: a file per tactic or group of tactics, such as `simp.gp`, `omega.gp`, `auto.gp`, and files of expected errors, as `simp_errors.gp` and `omega_errors.gp`, with `// ERROR` comments.
- **`omegacheck.gp`** tests the prelude's reflection library directly, with hand-written certificates passed to `CheckSound`.
- **Examples.** `examples/tactics.gp` uses every tactic and combinator, and `examples/testdata/errors/tactics.gp` and `automation.gp` their errors. `trace` is tested by `elab/testdata/trace.gp`, with `// NOTE` comments, and `-v` by `cmd/goproof`'s `TestCheck`.
- **Goals in errors.** `TestTacticErrorGoals` checks that every error inside a tactic block of `elab/testdata/*_errors.gp` shows its goals.
- **Specification.** The tactic examples in the specification are checked by `TestSpecification`.
- **The library.** `std/...` and the prelude's own proofs exercise the tactics on real proofs, and the kernel checks every term they build.
