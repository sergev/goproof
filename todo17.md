# M17: Stronger automation — tasks

M17 makes the routine algebra and arithmetic of the library automatic:

```go
import "std/list"

theorem Square(a, b Int) (a + b) * (a + b) == a*a + 2*a*b + b*b { ring }

theorem Parity(n Nat, h n % 2 == 1) (n + 1) % 2 == 0 { omega }

theorem NoneMem[A Type]() !(exists(a A) list.Mem(a, List[A].Nil)) { simp }

theorem MapId(xs List[Nat]) xs.Map(func(n Nat) { n + 0 }) == xs { simp }

theorem Chain(p, q, r Prop, hpq p -> q, hqr q -> r, hp p) r { auto(depth: 8) }

theorem Half(x, y rat.Rat, h1 x < y, h2 2*y <= 3) x < rat.Rat(3, 2) { linarith }
```

Design decisions, to be confirmed in T1:
- **`simp` under binders.**
  - Propositions are rewritten under `forall` and `exists` by congruence lemmas of the prelude with `<->`, which need no axiom.
  - Terms are rewritten under `func` literals through `Funext`, which depends on `Quot.Sound`: such a proof uses the axiom, and `#axioms` shows it. Moving `Funext` into the prelude needs `Quot.Sound` there; `std_test.go`'s `allowed` decides which packages may use it.
  - The bound variable becomes a local while its body is rewritten. Rules that mention it apply; conditional rules may use hypotheses about it, as `n > 0` from `forall(n Nat) n > 0 -> …`.
- **`simp *`** adds every hypothesis in scope to the listed rules, as Lean's `simp [*]`. The grammar takes `*` as an item of the list.
- **`simp?`** proves the goal as `simp` would, and reports, as a note, the `simp only …` call that suffices: the rules that rewrote something. The scanner reads `simp?` as one tactic name, since `?` is not a Go token; nothing else uses `?`.
- **Linear arithmetic in `simp`.**
  - On `Nat` and `Int`, `simp` puts sums of products of literals and atoms in a normal form: like terms collected, literals summed, atoms in a fixed order. `x + 1 + 1` becomes `x + 2`, and `2*a + b - a` becomes `a + b` on `Int`.
  - Comparisons of two such sums cancel their common terms. The proof reuses `omega`'s `Linear` and its soundness lemmas.
- **`ring`** proves equations of commutative semirings and rings by reflection, as `omega` does.
  - The prelude gets a polynomial normal form (`Poly`, `Norm`) over a class `CommSemiring[R]` with `+`, `*`, `0`, `1`, numerals, and `^` by literals, and `CommRing[R]` with `-`. Checking is computation (`Check`), and `CheckSound` makes it a proof.
  - The classes extend the prelude's operator classes (`Add`, `Mul`, `OfNat`), so `ring` works on what users write. `std/algebra`'s `Semiring` and `Ring`, whose operations are named `Plus` and `Times`, get instances of the prelude's classes; or they become those classes, if T6 finds that simpler. `Rat` is an instance too (T7).
  - Instances for `Nat` and `Int` are in the prelude. On `Nat`, subtraction is an atom.
  - `ring` fails with the two normal forms when they differ.
- **`omega`** becomes complete for linear integer arithmetic over the facts it reads:
  - equalities are solved exactly, over the integers, before Fourier–Motzkin elimination, which refutes parity contradictions as `2*a + 2 == 2*b + 1`;
  - inexact eliminations use dark and grey shadows, as the Omega test does. The certificate gains steps for them, and `Check` and `CheckSound` check them.
  - Closed subterms that are not literals, as `List.Nil.Length()`, are reduced, with a bound on the reduction, before they become atoms (Roadmap §4, gaps found in M15).
- **Rationals.** `std/rat` defines `Rat` as a normalized fraction: a structure of a numerator `Int`, a denominator `Nat`, and proofs that the denominator is positive and coprime with the numerator. So equality is structural and decidable, and needs no quotient or axiom, as in Lean's `Rat`.
  - `rat.Rat(n, d)` builds the fraction `n/d` from integers, dividing by their `Gcd`; `Nat` and `Int` coerce to `Rat`, and numerals are `Rat`s where one is expected.
  - `+`, `-`, `*`, `/` (with `x / 0 == 0`, as in Lean), `Inv`, `<`, `<=`, `Abs`, `Floor`, and `Ceil`, through the prelude's operator classes, with decidable order.
  - The classes `Field[K]` and `LinearOrderedField[K]` go in `std/algebra` or the prelude, as T7 settles: `ring` needs `CommRing`, which is in the prelude, and `linarith` needs the ordered field.
  - The `Gcd` of `std/nat` is extended to `Int`, as `nat.Gcd` of the absolute values.
- **`linarith`** proves goals of linear arithmetic over a `LinearOrderedField`, as `Rat`: hypotheses and the negated target, with `<`, `<=`, `==`, `!=` and sums of products by numerals. It reuses the Fourier–Motzkin core of `omega`, over the field, without tightening, and its certificate is checked by reflection, as `omega`'s, with `Check` computed on `Rat` coefficients. It is incomplete only where Fourier–Motzkin is: not at all over a field.
- **`auto`:**
  - takes keyed options as a call, `auto(depth: 8)`, with the default depth 5;
  - uses hint sets: the attribute `@auto` adds a lemma to the package's `auto` set, as `@simp` does, and `auto` applies it as it applies the listed ones;
  - tries `simp` as a step, after the cheaper steps;
  - caches the goals that failed at a depth, so that the search does not repeat them.

Do the tasks in order. Each one ends with something tested.

## T1. Specification
- [ ] Spec §7.8: `simp` under binders and its axiom, `simp *`, `simp?`, the linear normal form, `ring`, the complete `omega`, `linarith`, and the options and hints of `auto`. §9: `std/rat`. §6.10: the attribute `@auto`. §6.13: the new prelude classes and theorems. Appendix A, `doc/grammar.asdl`, and `doc/ast.asdl`: the grammar of `simp *`, `simp?`, `ring`, `linarith`, and `auto(…)`.
- [ ] `doc/Tactics.md`: the design of each, as far as it is settled.
- [ ] Roadmap.md: the decisions above, where they change the plan.
- Done when: `TestSpecification` passes, with the new examples marked `<!-- fragment -->` until the tasks that implement them are done, and `make asdl` passes.

## T2. Syntax
- [ ] The parser and the AST: `simp *` among the items of `simp`, `simp?`, `ring`, `linarith`, and `auto(depth: n)` with its keyed options. The formatter prints them.
- [ ] Golden tests in `syntax/testdata` and `format/testdata`; errors for an unknown option of `auto` and a misplaced `*`.
- [ ] `syntax.TacticNames` and the VS Code grammar, which `TestVSCodeGrammar` compares.
- Done when: the new forms parse, format, and round-trip, and the elaborator reports them as not implemented yet.

## T3. simp under binders
- [ ] The prelude: `ForallCongr`, `ExistsCongr`, and the lemmas that `simp` needs to rewrite a `forall` or `exists` whose body became `True` or `False`, as `ExistsFalse`.
- [ ] `tactic_simp.go`: rewrite propositions under `forall` and `exists`, with the bound variable as a local, and terms under `func` literals through `Funext`. Hypotheses of the body, as in `forall(n Nat) n > 0 -> …`, serve the conditional rules inside.
- [ ] `Funext` and its use of `Quot.Sound` where the spec puts them; `std_test.go`'s `allowed` and `#axioms` agree.
- [ ] Tests: the M15 gap `exists(a A) Mem(a, Nil) && …`, `Map` with an identity function literal, and a binder that shadows a hypothesis name. Remove the gap from Roadmap §4.
- Done when: the tests prove by `simp` alone, and a `simp` proof that rewrites no function literal uses no axiom.

## T4. simp *, simp?, and linear arithmetic
- [ ] `simp *`: every hypothesis in scope that is a usable rule, as an `==` or `<->`, or a proposition that becomes `<-> True`.
- [ ] `simp?`: the note with the `simp only` call, listing definitions and lemmas by the names the user can write, then hypotheses; the call it prints must prove the goal too.
- [ ] The linear normal form on `Nat` and `Int` as a step of `simp`, proved through `omega`'s `Linear`, with the soundness lemmas in the prelude.
- [ ] Tests in `elab/testdata` and `examples/`: `simp *` with hypotheses that rewrite each other; `simp?` whose suggestion is checked by running it, in a test that parses the note; `x + 1 + 1 == y + 2` simplified to `x == y`.
- Done when: the tests pass, `simp` does not loop on the library's goals (`elab/testdata`), and the exercises still check.

## T5. omega, complete
- [ ] Solve the equalities exactly: normalize by the GCD of the coefficients, which refutes an equation whose constant the GCD does not divide, and eliminate a variable with coefficient ±1, or reduce coefficients with the Omega test's modular step.
- [ ] Dark and grey shadows for inexact eliminations, as in Pugh's Omega test, with their steps in the certificate.
- [ ] The prelude: `Check` and `CheckSound` for the new steps, proved without axioms.
- [ ] Closed non-literal subterms reduced before they become atoms, with a bound on the reduction (the M15 gap `List.Nil.Length()`).
- [ ] Factor the Fourier–Motzkin core so that it does not depend on integers, for `linarith` (T8).
- [ ] Tests: the parity contradiction of M15, goals that need a dark shadow and a grey shadow, and a fuzz test that compares `omega` with brute force on small linear problems over bounded variables: whenever brute force finds no solution in the bounds that `omega` derives, `omega` must succeed. Remove the gaps from Roadmap §4.
- Done when: the tests pass, the fuzz test runs 3 minutes without a failure, and `goproof check std/...` takes no more than 10% longer.

## T6. ring
- [ ] The prelude: `CommSemiring[R]` and `CommRing[R]` over the operator classes, with their laws; instances for `Nat` and `Int`.
- [ ] `std/prelude/ring.gp`: polynomials with sorted monomials, `Norm`, `Check`, and `CheckSound`, proved from the class laws.
- [ ] `tactic_ring.go`: reify both sides over atoms, with numerals and `^` by literals; on `Nat`, subtraction is an atom. Apply `CheckSound`, which the kernel computes. On failure, show the two normal forms.
- [ ] `std/algebra`: connect its `Semiring` and `Ring` with the prelude's classes, so that `ring` proves their goals.
- [ ] Tests: the binomial square, `(a - b)*(a + b) == a*a - b*b` on `Int`, a goal over a user's instance of `CommRing`, and the failure message.
- Done when: the tests pass, and a 50-term polynomial identity checks in under a second.

## T7. Rationals
- [ ] `std/nat` and `std/prelude`: `Gcd` on `Int`, and the lemmas `Rat` needs: `GcdDvd` of quotients, coprimality of `a / g` and `b / g`.
- [ ] `std/rat`: `Rat`, the constructor `rat.Rat(n, d)`, numerals and coercions from `Nat` and `Int`, decidable equality, `+`, `-`, `*`, `/`, `Inv`, `Abs`, `Floor`, `Ceil`, `<` and `<=` with decidable instances, and printing in `#eval` as `3/2`.
- [ ] The laws: `Rat` is a `CommRing` (so `ring` works on it), a `Field`, and a `LinearOrderedField`; `Floor` and `Ceil` bound their argument. Settle where `Field` and `LinearOrderedField` live, and update the spec (§9, and §6.13 if the prelude).
- [ ] `std/README.md`: the package and its axioms (none). Exercises: the mean of two rationals lies between them, a geometric sum, and `1/2 + 1/3 == 5/6` by `decide`.
- Done when: `goproof check std/rat` passes with no axioms, `#eval` prints `5/6` for `rat.Rat(1, 2) + rat.Rat(1, 3)`, and `ring` and `decide` prove the exercises.

## T8. linarith
- [ ] The prelude or `std/rat`: the reflected linear arithmetic over a `LinearOrderedField`, terms and linear combinations with `Rat` coefficients, `Check` and `CheckSound`, proved from the field's laws.
- [ ] `tactic_linarith.go`: read the hypotheses and the negated target as `omega` does, eliminate with the shared Fourier–Motzkin core, over the field, and apply `CheckSound`. Non-linear subterms are atoms.
- [ ] The spec §7.8 and `doc/Tactics.md`; the grammar of `linarith`, with the AST and the VS Code grammar.
- [ ] Tests: goals with strict and non-strict bounds, equalities, a goal that needs several hypotheses scaled, and a failure that lists the facts; `examples/exercises` uses it.
- Done when: the tests pass, and `linarith` proves the exercises of T7 that are linear.

## T9. auto
- [ ] `auto(depth: n)`, with the depth checked to be from 1 to 20.
- [ ] `@auto` on theorems and constructors: the package's `auto` set, kept in views as `@simp` is, and used with those of the imports.
- [ ] `simp` as a step, after the cheaper ones, only if it closes the goal.
- [ ] A cache of the goals that failed at a depth, keyed by the goal's type and context up to renaming, cleared per `auto` call.
- [ ] Tests: a chain that needs depth 8, a goal closed by a hint, one closed by `simp` inside the search, and a search that the cache makes fast, with `-v` notes in `elab/testdata`.
- Done when: the tests pass, and `auto` on the failing goals of `examples/testdata/errors/automation.gp` fails no slower than before.

## T10. decide and unfold
- [ ] `decide` and instance resolution unfold reducible definitions to find a `Decidable` instance, so that `decide` proves `evens().Has(4)` (the M15 gap).
- [ ] `unfold` of a function whose body switches on a non-variable, as `List.Filter`, gives the equations' right sides, not the `BRecOn` term (the M15 gap).
- [ ] Tests for both. Remove the gaps from Roadmap §4.
- Done when: the tests pass, and the workarounds for them in `std/` and `examples/` are gone.

## T11. The library, without manual arithmetic
- [ ] Rewrite the proofs of `std/algebra`, `std/nat`, `std/list`, `std/order`, `std/rat`, and the prelude's `Nat` and `Int` laws where `ring`, `omega`, or `simp` now proves a step that is done by hand: `calc` chains of `AddComm` and `AddAssoc`, rewrites by distributivity, and case splits on parity.
- [ ] Shorten the exercises the same way.
- [ ] Count the lines saved, and note what is still manual and why.
- Done when: the M15, `std/algebra`, and `std/rat` lemmas need no manual arithmetic step that `ring`, `omega`, or `linarith` would prove, `goproof check std/...` passes with the same axioms per package, and the check is no slower than 10%.

## T12. Review
- [ ] `doc/Tutorial.md`: `ring`, `linarith`, `simp *`, `simp?`, and `auto(depth: n)`, in its section on automation, and `std/rat` in its library section. `doc/Tactics.md` and `doc/Elaborator.md`: the final design.
- [ ] Fuzz `FuzzCheck` (`./elab/`) and the `omega` fuzz test for 3 minutes each, under the usual limits (CLAUDE.md).
- [ ] `go vet ./...`, `make lint`, `make test`, `make check`, `make asdl`, `make -C doc`, and `npm test` in `vscode/`.
- [ ] Roadmap.md and CLAUDE.md: the automation, and the milestone range.
- Done when: all pass, CI is green, and this file's tasks are checked.
