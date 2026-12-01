# M7: Tactic framework — tasks

M7 makes tactic blocks (§7) work. Until now, a theorem body or a `proof { … }` could be only a lone `exact` or `sorry`. M7 adds the proof state, the tactics of §7.3–§7.7, and the combinators. It also completes what M6 and M6b left to it: `switch` on a family whose result depends on the scrutinee, recursion on proofs, and the missing equation theorems. Automation (`simp`, `decide`, `omega`, §7.8) remains for M11.

Design decisions:
- **Goals are metavariables.** Each goal is a metavariable of the elaborator (`meta.go`), with its local context and its type, the target. A tactic assigns the main goal, often to a term with new goal metavariables in it. The proof is the first goal's metavariable, instantiated when no goals are left. It is then settled by `finish` and checked by the kernel like any other term, so tactics stay outside the trust boundary.
- **Goals are opaque to unification.** Unification never assigns a goal metavariable. Only tactics do. Other metavariables that a tactic creates, such as the arguments of `apply`, are ordinary ones. Those that remain unassigned and are explicit become new goals.
- **Tactics live in `elab/`.** They need the elaborator's metavariables, unification, and `switch` compilation. They go in files `tactic*.go` of `elab/`, not in a package `tactic/`, which would import `elab` and be imported by it. CLAUDE.md is updated in T15.
- **Backtracking.** `try` and `for` restore the proof state. The state is the goal list together with the metavariable assignments and the diagnostics, all of which a snapshot saves and restores.
- **Case analysis reuses `switch`.** `cases` and `induction` build their case splits with the case tree of `switch` (`casetree.go`), with goals as the alternatives' bodies. So their index handling and error messages are the same as for `switch`.
- **`calc` before interfaces.** Chaining by an interface (§7.6) waits for interfaces (M10). Until then, `calc` chains `==` with any relation, through `Eq.Rec`, and `<=` and `<` on `Nat` with each other, through prelude lemmas. Other chains are an error that names M10.
- **Not in M7.** Automation (`simp`, `decide`, `omega`) is M11. Imports, which examples/tactics.gp uses, are M9. Tests copy the parts of that file that M7 checks.

Do the tasks in order. Each one ends with something tested.

## T1. Proof state
- [x] Represent the proof state as a list of goal metavariables. Run a tactic block: start with one goal, run the tactics in order, and close the block.
- [x] Report the errors of §7.1:
  - unsolved goals at the end, with the goals listed;
  - a tactic when there are no goals;
  - a failing tactic, with the goals at that point as notes.
- [x] Print goals as in §7.1: the context, one hypothesis per line, then `⊢ target`.
- [x] Port `exact` and `sorry` to the proof state. Accept `proof { … }` expressions (§5.13) wherever a term is expected, including the proofs of `decreasing` clauses (§6.9). Remove the M7 errors for both.
- Done when:
  - test files prove theorems with several `exact` steps in nested `proof` blocks;
  - examples/errors/tactics.gp reports "unsolved goals" and "no goals" at the right lines.

## T2. Basic tactics
- [x] `intro`, with names, patterns such as `{z, hz}`, and none. Primes avoid clashes. `!P` unfolds to `P -> False`.
- [x] `apply`: unify the conclusion after any number of arguments. The undetermined explicit arguments become goals, in order. An undetermined implicit argument is an error.
- [x] `assumption`, `exfalso`, `show`, `rfl` (for `==` and `<->`), and `revert`, which also reverts the hypotheses that depend on the reverted names.
- Done when: test files use each of them, and their failures in examples/errors/tactics.gp are reported.

## T3. Local definitions in tactic blocks
- [x] `h := e` and `var h T = e`: a proof adds a hypothesis whose value is forgotten, and any other term adds a `let` (§7.3).
- [x] Destructuring replaces the main goal by one in which the components are named, as a one-case `cases`. In the meantime, until T8, it supports single-constructor types without indices.
- Done when: test files use hypotheses, `let`s, and destructured existentials.

## T4. Constructors
- [x] `constructor` (the first constructor whose result matches), `left`, `right`, and `exists`, which then tries `rfl`.
- [x] `contradiction`: a proof of `False`, `P` with `!P`, `a != a`, or an equation between different constructors, the latter through `NoConfusion`. Hypotheses are compared after unfolding definitions.
- Done when: test files use each, and their failures are reported.

## T5. Rewriting
- [x] `rewrite h`: elaborate the rule, a lemma whose final type is `a == b` or `a <-> b`. Fill its parameters by the first instance of `a` in the target. Abstract every occurrence of that instance, and close the goal through `Eq.Rec`. A rule `a <-> b` needs the axiom `Propext` of std/logic (§8.7), so until M8 it is an error that names M8.
- [x] `<-`, several rules in order, `at h`, and `rfl` afterwards.
- [x] Report a left-hand side that does not occur ("did not find"), and an abstraction that is ill-typed (a motive that is not type-correct).
- Done when: the rewriting examples of examples/tactics.gp check, and the failure is reported.

## T6. Unfolding
- [x] `unfold f`: a non-recursive definition is replaced by its body, by δ and β. A recursive function is unfolded by one step, with its leaf equations (M6b): each occurrence whose arguments match a leaf is rewritten. `unfold f, g` in order, and `at h`.
- [x] Report a name that does not occur.
- Done when: `unfold add` turns `add(m, Succ(k))` into `Succ(add(m, k))` and leaves `add(Succ(k), m)`, as §7.4 says.

## T7. Dependent switch on families
- [x] Lift the M6 restriction of §5.11: a `switch` on a value whose indices are not variables may have a result that depends on the scrutinee. The motive takes heterogeneous equations (`HEq`) for the scrutinee, and the solution step turns them into `Eq` once the types agree.
- [x] Update §5.11, and the error that names M7.
- Done when: test files match on `Vec[A](n + 1)` with a result type that mentions the vector, and the kernel accepts the terms.

## T8. Case analysis
- [x] `cases e`: split the main goal by the constructors of `e`'s type, through the case tree of `switch` with the goal's target as the result. `e` may be any term. A term that is not a variable is generalized first.
- [x] Leave out the impossible constructors, and substitute the solved index equations in the goals.
- [x] Case blocks: clauses in any order, `default`, names for the fields, and `_`. Report a missing constructor ("missing case"), a clause for an impossible one ("impossible"), and a clause that leaves its goal open.
- [x] Without a case block, leave the goals in constructor order, with fields named as in the constructor.
- [x] Eliminating a proof into a target that is not a proposition is an error, as for `switch`.
- [x] Complete destructuring (T3) for any single-constructor type.
- Done when: test files use `cases` on `||`, `exists`, `Bool`, `Nat`, and `Even(n + 2)`, with and without case blocks, and the failures of examples/errors/tactics.gp are reported.

## T9. Induction
- [x] `induction x`: like `cases x`, with an induction hypothesis for each recursive field, built from `T.Rec`. `x` must be a local of an inductive type.
- [x] `generalizing m`: revert `m` and the hypotheses that depend on `x`, and introduce them again in each case under their own names.
- [x] Induction on proofs of inductive predicates, as `induction h` for `h Even(n)`: `Rec` of a `Prop` type eliminates into `Prop`.
- [x] Clause names: the fields, then the induction hypotheses. Without a case block, the hypotheses are named `ih`, with primes.
- Done when: `AddAccEq` of examples/tactics.gp checks, an induction on `Even(n)` proves a property of `n`, and "not an inductive type" is reported.

## T10. Recursion on proofs
- [x] ~~Derive `Below` and `BRecOn` for inductive predicates~~: impossible, since `Below` would be a proposition computed by recursion, which needs elimination into `Type`. Instead:
- [x] Compile recursion on a proof of an inductive predicate through `T.Rec` directly, with calls on the immediate subproofs as induction hypotheses (§6.9).
- [x] Update §6.9, which says that this waits for M7, and §8.4.
- Done when: a recursive theorem on `h Even(n)` checks, and so does one by mutual recursion on two predicates.

## T11. Calculations
- [x] `calc`: elaborate each step, with `_` as the previous right-hand side. Chain the steps, then close the goal up to definitional equality.
- [x] Chain `==` with any relation through `Eq.Rec`, and `<=` and `<` on `Nat` with each other. Add the `Nat` transitivity lemmas to the prelude, without axioms. Report other chains as an error that names M10.
- [x] Report a step whose proof has the wrong type.
- Done when: `CalcDemo` of examples/tactics.gp checks, a `Nat` chain mixing `<=` and `<` checks, and the failure is reported.

## T12. Combinators
- [x] The focus block `{ … }`, `try { … }`, `try { … } else { … }` with chains, `for { … }` (until it fails or changes nothing), and `all { … }`.
- [x] Snapshots of the proof state for `try` and `for`, including the metavariable assignments and the diagnostics that a failed alternative reported.
- Done when: `TryDemo`, `ForDemo`, `AllDemo`, and the focus blocks of examples/tactics.gp check.

## T13. The remaining equation theorems
- [x] Leaf and unfolding equations for bodies with a case split below the head of a leaf, as `Nat.Succ(switch n {…})`: the proof splits on the split's local wherever it occurs, so that both sides compute.
- [x] Leaf equations for bodies with index equations, by matching the constructors' indices. The unfolding equation of such a body still needs the motive of T7, and is left out.
- [x] Drop the `noUnfold` exception of the fuzz check where it no longer applies, and update §8.6.
- Done when: the functions `under` and `last` of elab/testdata/recursion_errors.gp have their equations, and the fuzz check holds.

## T14. Tests
- [x] Add examples/errors/tactics.gp to the list in cmd/goproof/errorcheck_test.go, and update its README entry.
- [x] Add test files for every tactic of §7.3–§7.7, including the parts of examples/tactics.gp that need neither imports nor automation.
- [x] Add a fuzz target or seeds for tactic blocks, and check that no goal metavariable reaches the kernel.
- Done when:
  - `go test ./...` passes;
  - the examples are formatted;
  - a limited fuzz run (CLAUDE.md) finds nothing.

## T15. Review
- [ ] Review `elab/` against spec §5.11, §5.13, §6.9, §7, §8.4, and §8.6.
- [ ] Record in `doc/spec.md` what M7 decided:
  - the goal display;
  - `calc` chains before interfaces;
  - any tactic behavior that the spec leaves open.
- [ ] Update `Roadmap.md` if M7 moved anything. Update `CLAUDE.md` for the tactic files of `elab/`, which replace the planned `tactic/` package.
- Done when:
  - `go vet ./...` and `go test ./...` pass;
  - the documents agree with the code.
