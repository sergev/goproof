# M8: Stdlib bootstrap — tasks

M8 writes the first standard library packages in Goproof: `std/logic`, `std/eq`, `std/nat`, `std/list`, `std/int`, and `std/classical`. They are proved with the tactics of M7, and they test them at scale. Imports are M9, so each package checks on its own, against the prelude only. What needs another package waits for M9.

Design decisions:
- **Standalone packages.** Each directory `std/<name>` is one package with the import path `"std/<name>"`. It uses only the prelude. A test checks every package. It requires no errors and no `sorry`, and only the axioms of §8.7 (`Propext`, `Choice`, `Quot.Sound`) where the package declares or allows them. `goproof check ./std/...` is M9.
- **Lemmas are methods.** Lemmas about a prelude type are methods on it, declared in the standard package (§6.5), as `Nat.AddComm` in `std/nat`. Their kernel names carry the package, as `"std/nat".Nat.AddComm` (§8.9).
- **No operators or numerals beyond Nat.** Interfaces are M10, so `+`, `*`, `<` and numerals stay as they are: built in for `Nat` (§5.7), and named functions for `Int`, as `Int.Add(a, b)`. The algebraic hierarchy via interfaces moves after M10.
- **`Int` joins the prelude.** §6.13 lists `Int` in the prelude, as Lean has it: `OfNat(n)` and `NegSucc(n)`. Its operations are functions in the prelude, and the lemmas about them are in `std/int`.
- **Classical logic waits in part.** `std/classical` declares `Choice` and what follows from it alone. Excluded middle needs `Propext` from `std/logic` too, so it waits for imports (M9).
- **Gaps found are fixed.** Proving a library will find gaps in the tactics and the elaborator. They are fixed as they come up, each with a test in `elab/testdata`, rather than worked around in the library.

Do the tasks in order. Each one ends with something tested.

## T1. Checking the standard packages
- [x] Check a directory under `std/` as the package whose import path is its path from `std/` on, as `"std/nat"`, both in `goproof check std/nat` and in a Go test.
- [x] Add a Go test that checks every package of `std/` except the prelude. It fails on an error, on a `sorry`, and on a theorem that depends on an axiom the package does not allow.
- [x] Add the standard packages to the seeds of `FuzzCheck`.
- Done when: a first package, `std/eq` with one lemma, passes the test, and a copy with a `sorry` fails it.

## T2. `std/eq`
- [x] Equality: `Subst`, `Eq.Mp`, `Eq.Mpr`, `CongrFun`, `Congr` (of a function and an argument), `CongrArg2`, `Ne.Symm`, and lemmas about `Cast`.
- [x] Heterogeneous equality: `HEq.Symm`, `HEq.Trans`, `HEq.OfEq`, and `HEq` of `Cast`.
- Done when: the package passes the T1 test, with no axioms.

## T3. `std/logic`
- [x] Declare `axiom Propext` (§8.7).
- [x] Lemmas on the connectives:
  - commutativity and associativity of `&&` and `||`, and their distributivity;
  - `Iff.Refl`, `Iff.Symm`, and `Iff.Trans`;
  - contraposition, `Not` of `||`, and the intuitionistic de Morgan laws;
  - `Exists` introduction and elimination forms, and `Not` of `Exists`;
  - `True` and `False` lemmas.
- [x] Rewriting with an equivalence (§7.4): when `Propext` is in the environment, `rewrite` turns `a <-> b` into `a == b` through it. Remove the M8 error of rewrite.
- [x] Lemmas proved by rewriting with equivalences, such as `(a && True) == a`.
- Done when: the package passes the T1 test, `#axioms` shows `Propext` only for the lemmas that rewrite with equivalences, and an `elab/testdata` test rewrites with `<->`.

## T4. `std/nat`
- [x] Addition and multiplication: zero and successor laws, commutativity, associativity, distributivity, and cancellation, as methods on `Nat`.
- [x] Order: `<=` reflexive, transitive, antisymmetric, and total; `<` irreflexive and transitive; how both relate to `+` and successor; `Le` as `Ble`, both ways.
- [x] Subtraction, division, and remainder: the basic laws that their kernel definitions allow, such as `n - n == 0`, `(n + m) - m == n`, and `n % 1 == 0`.
- [x] Decidable equality: `Beq` and its correctness both ways.
- Done when: the package passes the T1 test with no axioms, and its proofs use `induction`, `rewrite`, `calc`, and `cases`.

## T5. `std/list`
- [x] Functions on `List[A]`, universe-polymorphic: `Length`, `Append`, `Map`, `Foldr`, `Foldl`, `Reverse`, `Filter`, and `Get` with a proof of bounds.
- [x] The membership predicate `Mem`, as an inductive predicate.
- [x] Lemmas:
  - `Append` with `Nil`, and associative;
  - `Length` of `Append`, `Map`, and `Reverse`;
  - `Map` of `Append` and of a composition;
  - `Reverse` of `Append`, and `Reverse` twice;
  - `Foldr` of `Append`;
  - `Mem` of `Append` and of `Map`.
- [x] Their equation theorems (M6b) and `unfold` (M7) are what the proofs use.
- Done when: the package passes the T1 test with no axioms.

## T6. `Int`
- [x] Add `Int` to the prelude, with constructors `OfNat(n Nat)` and `NegSucc(n Nat)`, and the methods `Neg`, `Add`, `Sub`, and `Mul`, and the functions `NegOfNat` and `SubNatNat` (top-level: a function's namespace holds only its equations), as in Lean.
- [x] In `std/int`, the laws of a commutative ring:
  - zero, one, and negation;
  - commutativity and associativity of `Add` and `Mul`;
  - distributivity;
  - `Sub` as `Add` of `Neg`.
- [x] Update §6.13 for `Int`, and for the functions that stand in for its operators until M10.
- Done when: `#eval` computes with integers, and the package passes the T1 test with no axioms.

## T7. `std/classical`
- [x] Declare `axiom Choice` (§8.7).
- [x] Indefinite description from `Choice` alone: `Choose` for a proof of `exists(x A) p(x)`, and `ChooseSpec`, its property.
- [x] Record in §8.7 that excluded middle, which needs `Propext` too, waits for imports (M9).
- Done when: the package passes the T1 test, and `#axioms` shows `Choice` for `Choose`.

## T8. Tests
- [x] Every gap fixed in T2–T7 has a test in `elab/testdata`.
- [x] A limited fuzz run (CLAUDE.md) with the new seeds finds nothing.
- Done when:
  - `go test ./...` passes;
  - the examples are formatted.

## T9. Review
- [ ] Review the standard packages for naming consistency: methods on the types they are about, and capitalized names (§6.3).
- [ ] Record in `doc/spec.md` the standard packages and their axioms (§6.13, §8.7).
- [ ] Update `Roadmap.md`:
  - the algebraic hierarchy moves after interfaces (M10);
  - excluded middle and the packages' imports of each other move to M9.
- [ ] Update `CLAUDE.md` for the standard library and its test.
- Done when:
  - `go vet ./...` and `go test ./...` pass;
  - the documents agree with the code.
