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

Design decisions, in the spec since T1:
- **Packages.** The prelude keeps only what tactics need (Roadmap §5). The new types and lemmas go into packages named as Go names them, one topic each:
  - `std/option`, `std/sum`, `std/subtype`, `std/fin`: the types, their functions, and lemmas;
  - `std/bool`, `std/prod` (`Prod` and `Sigma`), `std/strings` (`Char` and `String`): lemmas on the prelude's types;
  - `std/order`: the order classes, `Min` and `Max`, and the instances;
  - `std/nat`: divisibility, `Gcd`, `Lcm`, primes, and `Pow`;
  - `std/set`: sets as predicates;
  - `std/list`: grows in place.
- **Divisibility has no operator.** `|` is bitwise or in Goproof (§5.7), as in Go. Divisibility is `nat.Dvd(a, b)`, a definition `exists(k Nat) b == a * k`, with a decidable instance. A Unicode `∣` can be added later as a long-term notation item.
- **Fin and index notation.** `Fin[n]` is a structure of a `Nat` and a proof that it is below `n`. A `Fin` index depends on the list's length, which an `Index[C, I, E]` instance cannot express, so lists are indexed by the method `xs.At(i Fin[xs.Length()])`, not by `xs[i]` (spec §5.6).
- **Deriving is an attribute**, not new syntax: `@derive(DecidableEq, Inhabited)` before a `type`, in the table of §6.10. The elaborator generates each instance as Goproof syntax and elaborates it like user code, so recursion on the type compiles as structural recursion and the kernel checks the result. Structures keep their automatic `DecidableEq` (§6.7.3). `Inhabited` is a new class of the prelude, which the generated instances need.
- **Sets** are a structure `Set[A]` holding a predicate: methods cannot be declared on an alias of a function type. Membership is `s.Has(x)`; set-builder notation is a literal of a function literal, `Set[Nat]{func(n Nat) { n > 2 }}`.
- **Naming** follows the prelude: CamelCase statements of what they prove, receiver first, as `LengthAppend` and `AddComm` (Appendix C); T2 writes the rules into `std/README.md` before the packages grow.
- **Axioms.** Each new package is constructive unless it says otherwise: `std_test.go`'s `allowed` gets an entry per package, empty except where `Propext`, `Quot.Sound`, or `Choice` is needed and justified.

Do the tasks in order. Each one ends with something tested.

## T8. Deriving
- [ ] The prelude: the class `Inhabited[A]` with `Default`, and instances for `Nat`, `Bool`, `List`, `Prod`, and the other prelude types.
- [ ] `@derive(DecidableEq)` on an inductive type: generate a function by a `switch` on both values, with a case per constructor pair, as syntax, and elaborate it. Recursive and parameterized types need the instances of their fields and parameters, as instance arguments.
- [ ] `@derive(Inhabited)`: the first constructor whose fields are inhabited.
- [ ] Errors: an unknown class, a type with no constructor for `Inhabited`, a field without decidable equality, and `@derive` on something that is not a `type`. Add them to `examples/testdata/errors/names.gp` or a new file.
- Done when: `decide` decides equations between values of a derived enumeration, a recursive tree, and a parameterized type.

## T9. simp tags
- [ ] Tag the lemmas of T3–T7 that rewrite towards a simpler form with `@simp`, following the guide, and check that `simp` does not loop on the library: a test runs `simp` on goals built from each package's functions.
- [ ] Gaps found in T3–T6:
  - a package's `@simp` lemmas reach `simp` only in declarations checked after them, so they depend on file order (`std/list/equations.gp` is named to come first), against "order does not matter" (§6);
  - `simp` leaves `True <-> p`, `p <-> True`, and `p <-> False`;
  - `decide` on `evens().Has(4)`, a definition that unfolds to a decidable proposition, finds no instance but `std/classical`'s, since resolution does not unfold `Has`;
  - `omega` takes `List.Nil.Length()` as an atom instead of reducing it to `0`;
  - `unfold` of a function with a `switch` on a non-variable, as `Filter`, leaves `BRecOn` (`FilterConsTrue` states the switch with `show`);
  - `subst` does not see through projections of constructors (`Mk(a, h).Val == Mk(b, h2).Val`).
  - `simp` matches a constructor in a rule's left side against any value of a structure, by eta: `set.HasMk`, `Set{p}.Has(x) <-> p(x)`, would rewrite every `s.Has(x)`, so it is not `@simp`;
  - `apply f(a, _)` left no goal for the hole and failed later (fixed in T4); the level unifier missed `imax(u+1, 1) == max(u+1, 1)` (fixed in T7, `kernel/level.go`).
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
