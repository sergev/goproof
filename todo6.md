# M6: Pattern matching and recursion — tasks

M6 adds `switch`, destructuring, and recursion. A `switch` compiles to `T.CasesOn`. A recursive definition compiles to a non-recursive term: through `T.BRecOn` for structural recursion, and through `WellFounded.Fix` for a `decreasing` clause (§6.9, §8.6). The kernel never sees recursion.

Design decisions:
- **Derived constants are ordinary declarations.** `CasesOn`, `NoConfusion`, `Below`, and `BRecOn` are built by the elaborator from `T.Rec`, as in Lean 4. The kernel checks them like any other definition. This includes the kernel's built-in `Nat` and `Bool`.
- **Switch compilation is in the elaborator.** It covers case trees, coverage, index unification for inductive families, and the motive. The kernel only checks the resulting `CasesOn` terms.
- **Well-founded recursion computes.** `#eval gcd(12, 18)` must reduce in the kernel (examples/gcd.gp). `WellFounded.Fix` reduces only when the `Acc` proof reduces to `Acc.Intro`, and the prelude proves well-foundedness with theorems, which the kernel never unfolds (§8.2). So the kernel gets one narrow change (T8): when ι-reduction needs the major premise of `Acc.Rec` in constructor form, it may unfold theorems there. Lean 4's kernel unfolds theorems in general. Proof irrelevance makes this sound, and a proof that uses an axiom just stays stuck.
- **Obligations without tactics.** Until M7, a `decreasing` clause's `proof { … }` must be a lone `exact` or `sorry`, as theorem bodies are. The default discharger of M6 is built into the elaborator and covers what M6's tests need: hypotheses in scope, closed goals decided by reduction, and a few prelude lemmas about `<` and lexicographic order. `omega` and the lemmas about `/` and `%` come with M11.
- **Not in M6.**
  - Equation theorems (§8.6) and nested inductive types are M6b.
  - Recursion on a proof of an inductive predicate (the `IBelow` variant) waits for M7, where `induction` needs it.
  - `if` and `if h := c` stay M10, so the hypotheses of §6.9 in M6 come only from `switch`.
  - Measures of types other than `Nat` and tuples of measures need `WellFoundedRelation` instances, which wait for M10.

Do the tasks in order. Each one ends with something tested.

## T1. Derived constants
- [x] For each inductive type `T` not in `Prop` that eliminates into any universe, generate after its group is added:
  - `T.CasesOn`, the non-recursive eliminator;
  - `T.NoConfusionType` and `T.NoConfusion`, which give injectivity of constructors and disjointness of different constructors;
  - `T.Below` and `T.BRecOn`, the course-of-values eliminator.
- [x] For a type in `Prop`, or one that eliminates only into `Prop`, generate only `T.CasesOn`. Recursion on proofs needs another construction, which waits for M7.
- [x] Add `PUnit` and `PProd` to the prelude, which `Below` needs, and `HEq`, which `NoConfusionType` needs for fields whose types depend on earlier fields.
- [x] Generate the same constants for `Nat` and `Bool` when the prelude loads.
- [x] The names live in the type's namespace: report a clash with a method, and list them in §6.7.2.
- Done when:
  - `#check` and `#print` show them for `Nat`, `List`, `Vec`, `Eq`, and a mutual group;
  - `#reduce` on `CasesOn` and `BRecOn` applied to constructors gives the expected values;
  - the kernel accepts each one.

## T2. Switch on simple types
- [x] Resolve patterns (§5.11):
  - a name that is a constructor of the scrutinee's type is a constructor pattern, and any other unqualified name is a variable;
  - `_`;
  - nested constructor patterns;
  - `{p, q}` for a single-constructor type;
  - bracket patterns `Cons[k](x, t)` for implicit constructor parameters.
- [x] Compile the cases into a case tree of `CasesOn`, tried in order:
  - several scrutinees, with one pattern per value;
  - alternatives with `|`;
  - `default`.
- [x] Build the motive from the expected type. A scrutinee that is a local variable is replaced by the pattern in the expected type and in the types of locals that depend on it, which are reverted and reintroduced. Any other scrutinee is matched as a value.
- [x] Report these errors (examples/errors/switch.gp):
  - a missing case, with an example of a value it misses, such as `missing case Zero`;
  - a case that can never match;
  - alternatives that bind different names, or the same names with different types;
  - the wrong number of patterns;
  - a constructor of another type.
- Done when:
  - test files switch on `Bool`, `Nat`, `List`, and a structure, with nesting, several scrutinees, alternatives, and `default`;
  - `#reduce` computes them (`beqNat` of examples/bool.gp recurses, so it waits for T7);
  - each error has a test.

## T3. Literal and `n + k` patterns
- [x] Compile `Nat` literal patterns and `p + k` patterns into nested `Succ` patterns, where the variable `p` binds the remainder.
- [x] Compile `Char` and `String` literal patterns through their constructors (§8.3).
- [x] Coverage counts these patterns as the constructor patterns they stand for, so `case 0`, `case 1`, and `case k + 2` together are complete.
- Done when:
  - `even2` (examples/parity.gp), without its recursion, and literal patterns on characters and strings elaborate and compute;
  - coverage errors name a missing literal, such as `missing case 1`.

## T4. Inductive families
- [x] When a constructor's indices must equal the scrutinee's indices, unify them, as Lean's dependent pattern matching does:
  - **solution:** an index that is a local variable is substituted;
  - **deletion:** equal sides are dropped, which the K-like reduction of `Eq` (§8.4) justifies;
  - **injection:** a constructor equal to the same constructor gives equations between their arguments (`NoConfusion`);
  - **conflict:** different constructors make the case impossible.
- [x] Omit impossible cases from coverage, so `head` on `Vec[A](n + 1)` needs only `Cons`. Report an index equation outside these four forms as an error that names it.
- [x] When the indices are distinct variables, generalize them with the scrutinee instead of taking equations. Otherwise the result may not depend on the scrutinee: that needs `HEq` equations, which wait for M7.
- [x] A switch with no cases splits a scrutinee whose indices are not variables, to show that no constructor fits, as Lean's `nomatch` does.
- [x] Generalize the indices of the scrutinee's type in the motive, so that `Vec.append` checks with result type `Vec[A](m + n)`.
- [x] Eliminating from a type in `Prop` that does not allow large elimination into a non-proposition is an error that mentions `Prop`, reported by the elaborator, not the kernel (examples/errors/elim.gp, §8.4).
- Done when:
  - `head` on `Vec` (examples/vec.gp) and non-recursive functions in the style of `append` and `toList` elaborate and compute;
  - switching on a proof of `Or` into `Prop` works;
  - switching on it into `Bool` is the `Prop` error.

## T5. Destructuring
- [x] Compile `a, b := e` with one right-hand side as a one-case switch (§5.10). The last name takes the rest, nested as in anonymous constructors.
- [x] Report a type with several constructors (`single-constructor`), and an existential taken apart in a block whose value is not a proof (`Prop`).
- Done when:
  - test files destructure pairs, `And`, `Sigma`, and `Exists` in proofs, including the three-name form of examples/logic.gp;
  - examples/errors/switch.gp and elim.gp report their destructuring cases.

## T6. Recursive groups
- [x] Remove the "recursion is not supported yet" error.
- [x] Elaborate a group of mutually recursive functions and theorems:
  - first all signatures;
  - then the bodies, with the members in scope as local constants of their signatures.
- [x] After elaboration, split the group by the calls that its bodies actually make. The conservative method rule of M5 (T8) may have joined declarations that do not call each other, and those are compiled separately.
- [x] Report a recursive group that contains an axiom or a type alias (§6.2), as M4 did. The members of a recursive group must have the same universe levels.
- [x] Report a theorem whose proof uses only itself, such as `circular` (examples/errors/termination.gp), as a termination error.
- Done when:
  - test files with recursive groups reach the termination check of T7;
  - a false method cycle (M5's methods_errors.gp) elaborates without recursion.

## T7. Structural recursion
- [x] For each parameter in turn, check that every recursive call passes, in that position, a variable bound by a constructor pattern on that parameter, at any depth, or the remainder of a `p + k` pattern (§6.9). Parameters before the recursive one that stay fixed become parameters of the motive.
- [x] Compile the body through `T.BRecOn`: replace each recursive call by the matching projection from `T.Below`. Each `T.CasesOn` on a value that a `Below` mentions generalizes that `Below`, so that its cases see the results for their fields; a call's argument is found there up to definitional equality, so `fib(k + 1)` works.
- [x] Support mutual recursion where every member recurses on a type of the same inductive group, which may be one type, such as `isEven` and `isOdd` on `Nat`. The motive of each type is the product of the members' result types.
- [x] When no parameter works, report a `termination` error at a call that does not decrease. Name the parameters that were tried.
- Done when:
  - `add`, `mul`, `length`, `append`, `reverse`, Vec's `append`, a `fib` that recurses two levels deep, `even2`, `isEven`/`isOdd`, and the size of a mutual tree type elaborate;
  - `#eval` computes each of them;
  - `loop` and `up` report `termination`.

## T8. Kernel: well-founded recursion computes
- [x] In ι-reduction of an eliminator of a type in `Prop`, such as `Acc.Rec`, if the major premise is not in constructor form after weak head normalization, unfold theorems at its head and retry. The kernel does not know `Acc` by name. Nothing else changes in the kernel.
- [x] Update §8.2 and §8.3 of the spec: theorems unfold only here.
- Done when:
  - kernel tests reduce `Acc.Rec` over a well-foundedness proof that is a theorem;
  - kernel tests show that a proof built from an axiom stays stuck;
  - `go test ./kernel` passes.

## T9. Well-founded recursion prelude
- [x] Add to the prelude:
  - `Acc`, `WellFounded`, `WellFounded.Fix`, `InvImage`, and `PSum`;
  - well-foundedness of `<` on `Nat`;
  - the lexicographic order `Prod.Lex` and its well-foundedness.
- [x] Prove these with switch and structural recursion (T7), with no axioms.
- [x] Add the lemmas that the default discharger uses: `n < n + 1` (`Nat.LtSuccSelf`) and `a < b → a < b + 1` (`Nat.LtSucc`), and the two constructors of the lexicographic order, `Lex` (a top-level type: a type cannot be declared in `Prod`'s namespace).
- [x] Pattern variables are metavariables until the scrutinee's type determines them, as in Lean; a determined one names its value in the case. A switch generalizes the indices that are variables and takes equations for the others, so `LexAcc` can match on `Lex(p, {xa, xb})`.
- [x] Fix bracket arguments of method calls, `x.f[C: …](…)`, a gap from M5.
- Done when:
  - the prelude loads;
  - `#axioms` reports no axioms for these lemmas;
  - `#reduce` of `WellFounded.Fix` on a small example computes.

## T10. Well-founded recursion
- [x] Elaborate a `decreasing` clause (§6.9):
  - a measure of type `Nat` orders by `<`;
  - an anonymous constructor `{a, b, …}` denotes nested pairs, ordered lexicographically.
- [x] Compile the definition through `WellFounded.Fix` on the measure's `InvImage`, with the varying parameters packed in `PSigma`s (added to the prelude). Each recursive call produces an obligation, with the hypotheses in scope, including those that `switch` generalized: each `T.CasesOn` generalizes the induction hypothesis of `Fix`, as for structural recursion.
- [x] Discharge obligations by:
  - the `proof { … }` after the measure, a lone `exact` or `sorry` until M7, elaborated at each call with the locals there in scope;
  - otherwise the default discharger: a hypothesis, a closed goal decided by reduction, or the prelude lemmas of T9, applied recursively through `Prod.Lex`.
- [x] Report an obligation that is not discharged, with the goal and its hypotheses: `n + 1 < n` in examples/errors/termination.gp.
- [x] Mutual recursion: every member has a `decreasing` clause, and all measures have the same type (§6.9). Compile the group through `PSum` of the parameter types. Report measures of different types.
- Done when:
  - `ack` (examples/gcd.gp), a halving function on `Nat`, and mutual recursion of two and three members elaborate;
  - `#eval ack(2, 3)` gives 9;
  - each error has a test.

## T11. Tests
- [x] Rewrite `grow` in examples/errors/termination.gp without `if`, which waits for M10.
- [x] Add `elim.gp`, `switch.gp`, and `termination.gp` to `TestErrorCheck`, and update examples/errors/README.md.
- [x] Add a recursive group with an axiom and mutual measures of different types to the negative examples, and remove them from the README's list of uncovered rules.
- [x] Add the new test files to the seeds of `FuzzCheck`: it takes every file of `elab/testdata`.
- Done when:
  - `go test ./...` passes;
  - a limited fuzz run (CLAUDE.md) of `FuzzCheck`, and of `FuzzKernel` after T8, finds nothing.

## T12. Review
- [ ] Review `elab/` against spec §5.10, §5.11, §6.9, and §8.4–§8.6.
- [ ] Record in `doc/spec.md` what M6 settled:
  - the names of the derived constants;
  - how the motive generalizes scrutinees and indices;
  - which index equations are solved;
  - what the default discharger does before M11.
- [ ] Update `Roadmap.md` if M6 moved anything, and `CLAUDE.md` for the new files of `elab/` and the kernel's theorem unfolding.
- Done when:
  - `go vet ./...` and `go test ./...` pass;
  - the documents agree with the code.
