# M14: Everyday tactics and diagnostics — tasks

M14 makes the common proof steps one tactic each, and makes failures say why:

```go
theorem Inj(m, n, k Nat, h Nat.Succ(Nat.Succ(m)) == Nat.Succ(Nat.Succ(n))) n + k == m + k {
	injection h as h1
	injection h1 as h2
	subst h2
	rfl
}

theorem Ext(f, g func(Nat) Nat, h forall(x Nat) f(x) == g(x)) f == g {
	funext x
	exact h(x)
}

theorem Spec(p func(Nat) Prop, h forall(n Nat) p(n), q Prop, hq p(3) -> q) q {
	specialize h(3)
	trace           // note: h p(3) … |- q
	exact hq(h)
}
```

Design decisions, to be confirmed in T1:
- **Naming with `as`.** A tactic that makes new hypotheses names them after `as`, an identifier recognized by position like `at`, `generalizing`, and `only` (§7.2): `injection h as h1, h2`, `generalize e == x as h`, `rename x as y`. Without `as`, names follow the rule for `cases` without a case block: after the fields, with primes as needed.
- **The new tactics:**
  - `subst h`, with `h` a hypothesis `x == e` or `e == x` where `x` is a local variable not in `e`: replaces `x` by `e` everywhere, and removes `x` and `h`. `subst x` finds such a hypothesis.
  - `injection h [as names]`, with `h` an equation between the same constructor: adds the equations of the fields, as simp's `ctorEq` does, proved by `NoConfusion`. Between different constructors, it closes the goal, as `contradiction`.
  - `specialize h(a, b)`: replaces hypothesis `h` with `h(a, b)`.
  - `generalize e == x [as h]`: replaces `e` in the target with a new variable `x`, and with `as`, adds `h e == x`.
  - `clear h1, h2`: removes hypotheses; fails if something else depends on them.
  - `rename x as y`: renames a local.
  - `funext x, y`: for a target `f == g` between functions, introduces the arguments and leaves `f(x, y) == g(x, y)`. It uses `Funext` of `std/logic`, so it needs that package in the environment, as `rewrite` with `<->` needs `Propext`.
  - `induction x using r`: `r` is an eliminator, a function or theorem whose result is `motive(x)` for an explicit `motive` parameter; its other explicit parameters become the cases, named after the parameters.
- **Destructuring a hypothesis in place.** `a, b := h`, and `cases h`, remove `h` from the context when it is a hypothesis that nothing else depends on, as Lean's `obtain` and `cases` do. Check what happens now, and specify it in §7.3 and §7.5.
- **Locations.** `at` already takes several hypotheses. M14 adds `at *`, all hypotheses and the target, and `|-` for the target among hypotheses: `simp at h, |-`.
- **`trace`** is a tactic, not a directive: it prints the proof state at its position as a note, with the goals as in a failure (§7.1), and changes nothing. A package with a note is not cached, so the note is printed on every check.
- **`-v`.** `goproof check -v` makes the failures of `auto`, `simp`, and `omega` carry notes of what they tried: `auto` the steps at each depth, `simp` the rewrites it made, and `omega` its case splits and the facts of each. Without `-v`, the messages are as now.

Do the tasks in order. Each one ends with something tested.

## T1. Specification
- [ ] Spec §7.4–7.5: `subst`, `injection`, `specialize`, `generalize`, `clear`, `rename`, `funext`, and `induction … using`, each with syntax, effect, failures, and a checked example. §7.3 and §7.5: destructuring and `cases` on a hypothesis remove it.
- [ ] Spec §7.4 and §7.8: `at *` and `|-` in `Location`. §7.7 or a new section: `trace`. §6.1: `-v`. §7.9: the grammar summary.
- [ ] Appendix B: tactic failures show the goals, mismatches show where the types differ, unsolved metavariables name their origin, and unknown names may get a suggestion.
- [ ] `doc/grammar.asdl` and the EBNF; validate it.
- Done when: `TestSpecification` passes, with the new examples marked `<!-- fragment -->` until the tasks that implement them are done.

## T2. Syntax
- [ ] AST nodes for the new tactics, `using`, `as`, and the new locations (`syntax/ast.go`, `doc/ast.asdl`); the parser (`syntax/tactic.go`) and the formatter.
- [ ] The elaborator reports the new tactics as "not supported yet (M14)" until their tasks are done.
- Done when: golden tests in `syntax/testdata` and `format/testdata` cover each form, and `make asdl` passes.

## T3. Context tactics
- [ ] `clear`, `rename`, and `specialize`, as operations on the main goal's context (`elab/tactic_*.go`), with the delayed abstraction of `intro` and `revert`.
- [ ] `generalize e == x [as h]`, through the generalization that `cases` uses on terms.
- [ ] Errors: an unknown name, a hypothesis that others depend on, a name already in use, a `specialize` of something that is not a function, a `generalize` whose term does not occur.
- Done when: `elab/testdata/context.gp` checks each tactic, and the errors are in `examples/testdata/errors/tactics.gp`.

## T4. Equations
- [ ] `subst h` and `subst x`, by `Eq.Rec` in the direction that eliminates the variable; the hypotheses that mention it are reverted and introduced again.
- [ ] `injection h [as names]`, reusing simp's `ctorEq` and `noConfusion` from `contradiction`.
- [ ] Errors: `subst` when neither side is a variable or the variable occurs on the other side; `injection` on a hypothesis that is not an equation of constructor applications.
- Done when: `elab/testdata/subst.gp` covers both directions, dependent hypotheses, and nested constructors, and the errors are tested.

## T5. Extensionality, destructuring, and custom induction
- [ ] `funext x, y`: through `Funext`; an error naming `std/logic` when it is not in the environment.
- [ ] Destructuring and `cases` on a hypothesis remove it, as decided in T1. Regenerate the `.out` files and review the changes in the printed goals.
- [ ] `induction x using r`: instantiate the eliminator's motive with the target abstracted over `x`, and make its explicit minor premises the cases. Errors: `r` has no motive, or its major premise does not fit `x`.
- Done when: test files cover each, including `induction … using` with an eliminator written as a theorem.

## T6. Locations
- [ ] `at *` and `|-` for `simp`, `rewrite`, and `unfold`. `at *` skips hypotheses it cannot change, and fails only if it changes nothing.
- Done when: tests cover a mix of hypotheses and the target, and `at *` with dependent hypotheses.

## T7. trace
- [ ] `trace`: a note at its position with the proof state, as `noteGoals` prints it, and "no goals" when there are none.
- [ ] `examples/testdata/errors/`: the errorcheck harness matches notes only as part of an error, so test `trace` with a golden `.out` in `elab/testdata` instead.
- Done when: `trace` in a proof prints the goals, and the proof still checks.

## T8. Diagnostics
- [ ] **Goals on every tactic failure.** An error raised inside a tactic, such as a type mismatch in `exact e`, gets the goal notes too: the tactic runner keeps the current proof state, and `errorf` adds its goals. A test checks every error at a tactic in `elab/testdata/*_errors.gp` for a `|-` note.
- [ ] **Mismatches.** When the expected and found types print alike, or differ only deep inside, show the first differing subterms as a note, and unfold the heads of both, one step at a time, while they print alike and unfolding makes progress.
- [ ] **Origins.** Every unsolved metavariable names its origin, as "the implicit argument A of Eq.Refl": audit the `newMeta` calls, and the messages in `elab/expr_test.go`.
- [ ] **Suggestions.** "undefined: x" gets a note "did you mean y?" for a name in scope within a small edit distance: locals, package names, imports, the prelude, and members after a `.`.
- Done when: the error files and golden outputs show each, and `examples/testdata/errors/names.gp` has a suggestion.

## T9. -v for automation
- [ ] `goproof check -v`, passed as `Config.Verbose`.
- [ ] `auto`: the steps tried at each depth. `simp`: the rewrites made, rule and result. `omega`: the case splits and the facts of each. Bounded, so that a failure prints at most about 50 notes.
- Done when: a test in `cmd/goproof` runs a failing `auto`, `simp`, and `omega` with and without `-v`.

## T10. Use the tactics
- [ ] `examples/`, including the TPiL ports: replace the workarounds that a new tactic does better, as `injection` in `tpil/indtypes/tactics.gp` and `funext` for `apply logic.Funext` in `tpil/axioms/axioms.gp`. Look for others.
- [ ] `doc/Tutorial.md`: introduce `subst`, `specialize`, and `trace` where they help. `doc/Tactics.md`: the new tactics. `doc/Terminology.md`: new words, if any.
- Done when: `goproof check std/...` and the examples pass with no `sorry`, and `goproof fmt -l examples std` prints nothing.

## T11. Review
- [ ] Re-read §7 of the spec against the implementation.
- [ ] Fuzz `FuzzParse` (`./syntax/`) and `FuzzFormat` (`./format/`) for 3 minutes each, with the new tactics in the seed corpus, under the usual limits (CLAUDE.md).
- [ ] `go vet ./...`, `make test`, and `make check`. Check `doc/*.asdl` with `make asdl`, and build the documents with `make -C doc`.
- [ ] Roadmap.md and CLAUDE.md: the new tactics and diagnostics.
- Done when: all pass, CI is green, and this file's tasks are checked.
