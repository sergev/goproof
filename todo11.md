# M11: Automation — tasks

M11 adds automation, all as tactics of the elaborator that produce terms the kernel checks:
- `decide`;
- `simp`, with `@simp` lemma sets;
- `omega`, for linear arithmetic over `Nat` and `Int`;
- a basic `auto`.

`omega` completes the default proof of `decreasing` obligations (§6.9). With them, the examples in `examples/` check as one package.

Design decisions:
- **Everything is checked by the kernel.** The tactics search in Go and emit proof terms. No tactic adds a declaration or trusts its own result.
- **`decide` evaluates by kernel reduction.** It resolves `Decidable[P]`, and checks that `decide[P](inst)` reduces to `true`. The proof is `OfDecideEqTrue(inst, Eq.Refl)`, whose check repeats the evaluation in the kernel.
- **`simp` needs no axioms.** Terms are rewritten with `==` proofs, built by congruence (`CongrArg`, `CongrFun`). Propositions are rewritten with `<->` proofs, built by congruence lemmas for the connectives. A rewritten target is turned back into the original by `Iff.mpr`, so no `Propext` is needed. Some rewrites would need an axiom, and `simp` does not make them:
  - under binders, which needs `Funext`;
  - inside a proposition used as a term, as in `f(p)` with `p : Prop`.
- **`omega` works by reflection.** The prelude declares:
  - linear constraints over `Int`, as data;
  - their meaning, `Eval`;
  - a certificate checker, with a theorem that a checked certificate refutes the constraints.

  The tactic does several things:
  - It finds the atoms.
  - It states each hypothesis and the negated goal as constraints whose `Eval` is definitionally the user's proposition.
  - It finds a certificate in Go: Fourier–Motzkin with exact elimination and tightening, like Lean's `omega`, without dark and grey shadows.
  - It applies the theorem. The kernel then evaluates the checker on concrete numbers.
- **The library of automation is in the prelude.** Proofs produced by tactics must work in every package, so what they refer to is in the prelude:
  - `OfDecideEqTrue` and the `<->` congruence lemmas;
  - the `omega` checker, with the laws of `Int` it needs.

  Those laws move from `std/int` to the prelude, as methods of `Int`, so their names do not change. The prelude loads in about 50 ms, so it can grow.
- **`@simp` sets work like instances.** A package's `@simp` theorems are used in the packages that import it, directly or not. They are carried through views and the cache.

Do the tasks in order. Each one ends with something tested.

## T1. decide
- [x] Declare `OfDecideEqTrue` in the prelude.
- [x] The tactic `decide` (§7.8):
  - resolve `Decidable[P]` for the target `P`;
  - reduce `decide[P](inst)` with the kernel;
  - close the goal if it is `true`.
- [x] Report a decision that evaluates to `false`, one that does not reduce (an axiom or a free variable in the way), and a target without an instance. Remove the M11 error for `decide`.
- Done when:
  - `TwoPlusTwo` in examples/bool.gp checks;
  - `DecideDemo` in examples/tactics.gp checks;
  - the `Pos` and `Fermat` proofs in examples/nat.gp check;
  - the errors are tested.

## T2. Simp sets
- [x] `@simp` on a theorem whose statement, after its parameters and hypotheses, is an equation `a == b`, an equivalence `p <-> q`, a negation `!p`, or another proposition `p`. A negation is used as `p <-> False`, and another proposition as `p <-> True`. Report other statements at the attribute.
- [x] Register the `@simp` theorems of a package. Use those of the imported packages, transitively, and the prelude's. Carry them through views and the cache, and bump the cache version.
- [x] Mark the basic laws `@simp` in the prelude and the standard library:
  - `+ 0`, `* 1`, and `* 0` on `Nat` and `Int`;
  - `and`, `or`, and `not` on `Bool`;
  - `True` and `False` with the connectives;
  - `a == a`.
- Done when: test files register lemmas, including from an imported package (a module of `elab/testdata/mods`), and invalid `@simp` statements are reported.

## T3. The simp engine
- [x] Rewrite the target bottom-up, to a fixed point:
  - **Terms.** Each rule rewrites an instance of its left side. Proofs are combined by congruence over applications, and dependent arguments are left alone.
  - **Propositions.** Rewrite them through `&&`, `||`, `!`, `->`, and `<->`, with `<->` proofs from congruence lemmas in the prelude, and through `==`, by rewriting its sides.
  - **Binders.** Do not rewrite under them. Record this in the spec.
- [x] Close the goal when the target becomes `True`, or `a == a`. Otherwise replace the target, through `Iff.mpr`.
- [x] `simp`, `simp f, h`, and `simp only f, h` (§7.8):
  - a listed definition rewrites by its equation theorems (`f.Eq1`, …), or is unfolded if it has none;
  - listed hypotheses and lemmas are rules;
  - `only` drops the default set.
- [x] Fail if nothing changed. Bound the number of steps, and report a rewrite that does not terminate. Remove the M11 error for `simp`.
- Done when: `SimpAddZero` in examples/nat.gp checks, and test files cover rules of each form, the congruences, and the failures.

## T4. More of simp
- [x] `simp at h`:
  - rewrite the hypothesis with `Iff.mp`, as a new local of the same name;
  - close the goal if it becomes `False`.
- [x] **Conditional rules.** A rule with hypotheses applies when `simp` proves them, recursively, to a small depth.
- [x] **Permutation rules.** A rule whose sides are equal up to its variables, such as `AddComm`, applies only when it makes the term smaller in a fixed order of terms, so that it cannot loop.
- [x] **Ground terms.** Reduce closed arithmetic on `Nat` literals, as `2 + 3` to `5`, by kernel computation. Rewrite closed decidable propositions, as `3 < 2`, to `True` or `False` by their decision.
- Done when: `SimpAtDemo` in examples/tactics.gp checks, and test files cover each feature.

## T5. Arithmetic in the prelude
- [x] Move the laws of `Int` that the automation needs from `std/int` to the prelude, as methods of `Int`: the commutative ring, and the order with its compatibility with `+` (multiplication comes with T6). Done by moving `std/nat` and `std/int` whole, since the laws of `Int` rest on those of `Nat`; the packages are gone.
- [x] Add to the prelude:
  - the laws of `Nat` division and remainder: `DivAddMod` and `ModLt`. `DivLe` and `DivLt` are left to `omega`, which derives them from these two.
  - the casts from `Nat` to `Int`, with their laws for `+` and `*` (definitional), `-`, `<=`, and `<`.
  - Floor division of `Int` is not needed: a certificate of `omega` gives the tightened constant, which the checker verifies (T6).
- [x] Keep `std/algebra` checking, with the same exported names.
- Done when: `goproof check std/...` passes, and the prelude still loads quickly.

## T6. The omega checker
- [x] In the prelude (`omega.gp`), the reflected linear arithmetic, with terms `Term` whose `Denote` is the user's expression definitionally, and `Linear` with `DenoteLinear`:
  - linear combinations, as a constant and a `List[Int]` of coefficients;
  - constraints `0 <= l` and `0 == l`;
  - their meaning `Eval(c, atoms)`, under a list of atoms.
- [x] A certificate checker, with its soundness theorem: a certificate that checks refutes the constraints. Its steps:
  - non-negative linear combinations;
  - tightening by the gcd of the coefficients;
  - a constraint with no atoms that is false.
- [x] Prove the theorem without axioms.
- Done when: test files refute small systems with hand-written certificates by `Eq.Refl`, and the kernel evaluates the checker on them.

## T7. The omega tactic
- [ ] **Translation.**
  - Find the atoms of the hypotheses and the negated target, over `Nat` and `Int`: `+`, `-`, `*` by a literal, `/` and `%` by a literal, `<`, `<=`, `==`, `!=`, `!`, `&&`, `||`, and `->`.
  - Cast `Nat` atoms to `Int`, with their non-negativity.
  - Split `Nat` subtraction by cases.
  - Give `/` and `%` by a literal new atoms, with their bounds.
  - Split disjunctions by cases.
- [ ] **Search.** Fourier–Motzkin with exact elimination of equations and tightening, which records a certificate. Report a failure, with the facts used.
- [ ] **Proof.**
  - Each hypothesis is converted to its constraint by conversion or by the cast laws.
  - The certificate's soundness theorem is applied with `Eq.Refl`.
  - The cases are combined.

  Remove the M11 error for `omega`.
- Done when:
  - `OmegaDemo` in examples/tactics.gp checks;
  - `log2` in examples/gcd.gp checks;
  - test files cover `Nat` and `Int` goals, subtraction, `/` and `%` by literals, disjunctions, and failures.

## T8. The default decreasing prover
- [ ] After the steps of M6, the default proof of an obligation tries `omega` with the hypotheses in scope. It also tries `ModLt` and `DivLt` for `%` and `/`, with the hypotheses that the divisor is not zero, or above 1 (§6.9).
- [ ] Remove "Until M11 it is a simpler prover" from §6.9.
- Done when: `gcd` in examples/gcd.gp checks without a proof, and the recursion tests still pass.

## T9. auto
- [ ] Specify `auto` and `auto f, g` in §7.8, the grammar of §7.9, `doc/grammar.asdl`, and `doc/ast.asdl`, and parse them.
- [ ] A depth-first search with backtracking, to a depth of 5. Its steps:
  - `intro`;
  - `assumption` and `rfl`;
  - `constructor` on `&&`, `<->`, and `True`;
  - `left` and `right`;
  - destructuring `&&` and `exists` hypotheses;
  - applying hypotheses and the listed lemmas;
  - `decide` on closed goals and `omega` on arithmetic ones.
- [ ] Report a failure, and leave the proof state as it was.
- Done when: test files prove propositional tautologies, chains of listed lemmas, and goals that mix logic with arithmetic, and the failure is tested.

## T10. The examples as one package
- [ ] Resolve the clashes between examples and the prelude or each other: `Symm` in examples/eq.gp, and `NotNot` in examples/logic.gp and examples/tactics.gp.
- [ ] Fix what else keeps `goproof check examples` from passing. Only `sorry` warnings may remain.
- [ ] Add a test in `cmd/goproof` that checks `examples` as one package.
- Done when: the test passes, and the examples are formatted.

## T11. Tests
- [ ] Add examples/errors/automation.gp, covering:
  - an invalid `@simp` statement;
  - `simp` without progress, and a rewrite that does not terminate;
  - `decide` that evaluates to `false`, and one that does not reduce;
  - `omega` and `auto` failures.

  Add it to the list in cmd/goproof/errorcheck_test.go, and to its README.
- [ ] Test files cover every rule of §7.8.
- Done when:
  - `go test ./...` passes;
  - the examples are formatted;
  - a limited fuzz run (CLAUDE.md) finds nothing.

## T12. Review
- [ ] Review `elab/` against spec §6.9, §6.10, §7.8, and §7.9.
- [ ] Record in `doc/spec.md`:
  - the rewriting of `simp`, and what it does not rewrite;
  - the fragment of `omega`, and its incompleteness without dark and grey shadows;
  - the steps of `auto`;
  - the library of automation in the prelude.

  Remove "(M11)" from §7.8 and §6.10.
- [ ] Update `Roadmap.md` if M11 moved anything, and `CLAUDE.md` for the new files of `elab/` and the prelude.
- Done when:
  - `go vet ./...` and `go test ./...` pass;
  - the documents agree with the code.
