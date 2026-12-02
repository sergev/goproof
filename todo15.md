# M15: Standard library, first growth — tasks

M15 lets a newcomer prove textbook facts about numbers, lists, and options without first writing basic lemmas:

```go
import (
	"std/list"
	"std/nat"
	"std/option"
)

theorem LengthFilter(xs List[Nat], p func(Nat) Bool) xs.Filter(p).Length() <= xs.Length() {
	exact xs.LengthFilterLe(p)
}

theorem DvdSum(a, b, c Nat, h1 nat.Dvd(a, b), h2 nat.Dvd(a, c)) nat.Dvd(a, b + c) {
	exact nat.DvdAdd(h1, h2)
}

theorem Infinite(n Nat) exists(p Nat) p >= n && nat.Prime(p) { exact nat.ExistsPrimeGe(n) }

@derive(DecidableEq, Inhabited)
type Color inductive { Red; Green; Blue }

theorem Distinct() Color.Red != Color.Blue { decide }
```

Design decisions, to be confirmed in T1:
- **Packages.** The prelude keeps only what tactics need (Roadmap §5). The new types and lemmas go into packages named as Go names them, one topic each:
  - `std/option`, `std/sum`, `std/subtype`, `std/fin`: the types, their functions, and lemmas;
  - `std/bool`, `std/prod` (`Prod` and `Sigma`), `std/strings` (`Char` and `String`): lemmas on the prelude's types;
  - `std/order`: the order classes, `Min` and `Max`, and the instances;
  - `std/nat`: divisibility, `Gcd`, `Lcm`, primes, and `Pow`;
  - `std/set`: sets as predicates;
  - `std/list`: grows in place.
- **Divisibility has no operator.** `|` is bitwise or in Goproof (§5.7), as in Go. Divisibility is `nat.Dvd(a, b)`, a definition `exists(k Nat) b == a * k`, with a decidable instance. A Unicode `∣` can be added later as a long-term notation item.
- **Fin and index notation.** `Fin(n)` is a structure of a `Nat` and a proof that it is below `n`. Index notation on lists with a `Fin` index depends on the list's length, which an `Index[C, I, E]` instance cannot express. T1 settles it: `xs.At(i Fin(xs.Length()))` as a method, and `xs[i]` only if the elaborator can resolve such an instance.
- **Deriving is an attribute**, not new syntax: `@derive(DecidableEq, Inhabited)` before a `type`, in the table of §6.10. The elaborator generates each instance as Goproof syntax and elaborates it like user code, so recursion on the type compiles as structural recursion and the kernel checks the result. Structures keep their automatic `DecidableEq` (§6.7.3). `Inhabited` is a new class of the prelude, which the generated instances need.
- **Sets** are `type Set[A Type] = func(A) Prop`. Membership is `s.Has(x)`, a method that reduces to `s(x)`; `Subset`, `Union`, `Inter`, and `Compl` are functions; set-builder notation is a function literal, `func(n Nat) { n > 2 }`.
- **Naming** follows the prelude: CamelCase statements of what they prove, receiver first, as `LengthAppend` and `AddComm` (Appendix C); T2 writes the rules into `std/README.md` before the packages grow.
- **Axioms.** Each new package is constructive unless it says otherwise: `std_test.go`'s `allowed` gets an entry per package, empty except where `Propext`, `Quot.Sound`, or `Choice` is needed and justified.

Do the tasks in order. Each one ends with something tested.

## T1. Specification
- [ ] Spec §9: the new packages, with one line each, and the axioms each may use. §6.10: `@derive(…)` and the classes it accepts. §6.13: `Inhabited` among the predeclared names.
- [ ] Spec §5.6: settle index notation with `Fin`, as above.
- [ ] Roadmap.md: the decisions on `Dvd` and deriving, if they change the plan.
- Done when: `TestSpecification` passes, with the new examples marked `<!-- fragment -->` until the tasks that implement them are done.

## T2. Library guide
- [ ] `std/README.md`: what goes in the prelude and what in packages; one package per topic; naming of functions, theorems, and their receivers; `@simp` on statements that rewrite towards a simpler form; the axioms each package may use; and how to test a package.
- [ ] Check the existing `std/` against it, and rename what does not follow, with the examples that use it.
- Done when: the guide is written, and `goproof check std/...` and the examples pass.

## T3. Data types
- [ ] `std/option`: `Option[A]` with `None` and `Some`, `Map`, `Bind`, `GetD`, `IsSome`, and their lemmas.
- [ ] `std/sum`: `Sum[A, B]` with `Inl` and `Inr`, `Elim`, `Swap`, and lemmas. `std/subtype`: `Subtype[A, p]`, with `Val` and `Property`, and extensionality.
- [ ] `std/fin`: `Fin(n)`, with numerals through `OfNat` where `n` is a successor, `Val`, `Last`, `Succ`, `CastSucc`, extensionality, and a decidable equality.
- [ ] `std/bool`: the laws of `not`, `and`, `or`, and `decide`, mostly `@simp`. `std/prod`: `Fst`, `Snd`, `Swap`, and extensionality, for `Prod` and `Sigma`. `std/strings`: `Length`, `Append`, `Data`, and the lemmas relating them to `List[Char]`.
- Done when: each package checks with no `sorry` and its allowed axioms, and has a test file in its directory's examples, or in `elab/testdata`, that uses its main lemmas.

## T4. Order
- [ ] `std/order`: `Preorder`, `PartialOrder`, and `LinearOrder`, as interfaces with laws over the prelude's `LE` and `LT`, embedded as the algebra hierarchy is (§6.7.3).
- [ ] Instances for `Nat`, `Int`, and `Bool`. `Min` and `Max` for a `LinearOrder`, with their lemmas; on `Nat` and `Int`, equal to the prelude's.
- [ ] `Trans` instances so that `calc` chains `<=`, `<`, and `==` on any `Preorder`.
- Done when: generic lemmas, as `LeTrans` and `MaxComm`, are used at `Nat`, `Int`, and a user type in a test, and a `calc` chain on a user order checks.

## T5. Arithmetic
- [ ] `std/nat`: `Dvd`, its decidable instance, and its laws (reflexive, transitive, antisymmetric, `DvdAdd`, `DvdMul`, `DvdSub`).
- [ ] `Gcd` and `Lcm`, moved from `examples/gcd.gp` and generalized: `GcdDvdLeft`, `GcdDvdRight`, `DvdGcd`, `GcdComm`, `GcdMulLcm`. The examples then import them.
- [ ] `Prime`, its decidable instance, `ExistsPrimeDvd` (every number above 1 has a prime factor), and `ExistsPrimeGe` (infinitely many primes), through the factorial.
- [ ] `Pow` lemmas: `PowAdd`, `PowMul`, `PowLe`, `OnePow`, `PowPos`.
- Done when: `decide` proves `nat.Prime(97)`, and the infinitude of primes checks without axioms.

## T6. Lists
- [ ] `std/list`: lemmas on `Length`, `Append`, `Map`, `Filter`, `Reverse`, `Foldr`, and `Foldl`, the missing ones of each pair, mostly `@simp`.
- [ ] Membership: `Mem` lemmas for each function, and its decidable instance for a `DecidableEq` element type.
- [ ] `Get` and `At` with their lemmas; `Take`, `Drop`, `Zip`, `All`, and `Any`.
- [ ] `Sorted` (with respect to a relation), `Perm` as an inductive predicate, and their basic lemmas: `Perm` is an equivalence, preserves `Length` and membership, and `Reverse` is a permutation.
- Done when: a test proves that insertion sort returns a sorted permutation, using only the library's lemmas.

## T7. Sets
- [ ] `std/set`: `Set[A]`, `Has`, `Subset`, `Union`, `Inter`, `Compl`, `Empty`, `Univ`, and their laws; set extensionality through `Funext` and `Propext`, the package's allowed axioms.
- Done when: a test proves the distributive and De Morgan laws of sets, by `simp` where it can.

## T8. Deriving
- [ ] The prelude: the class `Inhabited[A]` with `Default`, and instances for `Nat`, `Bool`, `List`, `Prod`, and the other prelude types.
- [ ] `@derive(DecidableEq)` on an inductive type: generate a function by a `switch` on both values, with a case per constructor pair, as syntax, and elaborate it. Recursive and parameterized types need the instances of their fields and parameters, as instance arguments.
- [ ] `@derive(Inhabited)`: the first constructor whose fields are inhabited.
- [ ] Errors: an unknown class, a type with no constructor for `Inhabited`, a field without decidable equality, and `@derive` on something that is not a `type`. Add them to `examples/testdata/errors/names.gp` or a new file.
- Done when: `decide` decides equations between values of a derived enumeration, a recursive tree, and a parameterized type.

## T9. simp tags
- [ ] Tag the lemmas of T3–T7 that rewrite towards a simpler form with `@simp`, following the guide, and check that `simp` does not loop on the library: a test runs `simp` on goals built from each package's functions.
- Done when: the routine goals of the exercises in T10 close by `simp` or `simp` and one more step.

## T10. Exercises
- [ ] `examples/exercises/`: about 30 textbook exercises, as one package, each a theorem with a short proof: arithmetic (parity, sums, divisibility, gcd, primes), lists (reverse, length, membership, sorting), options, sets, and orders.
- [ ] `make check` and `TestExamples` check the package; it is formatted.
- Done when: every proof is a few lines, and uses the library rather than lemmas of its own.

## T11. Review
- [ ] `doc/Tutorial.md` §8: the new packages, with an example. README.md: the library in a sentence.
- [ ] Fuzz `FuzzCheck` (`./elab/`) for 3 minutes, with the new packages and exercises in the seed corpus, under the usual limits (CLAUDE.md).
- [ ] `go vet ./...`, `make test`, `make check`, `make asdl`, and `make -C doc`.
- [ ] Roadmap.md and CLAUDE.md: the library, and the milestone range.
- Done when: all pass, CI is green, and this file's tasks are checked.
