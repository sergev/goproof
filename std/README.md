# The standard library

The standard library is written in Goproof and embedded in the checker (`std.go`). The language specification lists its packages (§9) and the prelude's names (§6.13). This guide says where a definition or lemma goes, how to name it, and how to test it.

## Prelude or package

The prelude (`std/prelude`) is every package's universe block, and tactics build terms from it. It holds only:
- the types and classes that notation and tactics refer to: `Eq`, the connectives, `Nat`, `Int`, `Bool`, `List`, `Char`, `String`, `Prod`, `Decidable`, `Inhabited`, the operator classes;
- the laws that automation needs in every package: those of `Nat` and `Int`, `simp`'s congruence lemmas, the reflection of `omega` and `ring`, and the classes `CommSemiring`, `CommRing`, `Field`, and `LinearOrderedField` that `ring` and `linarith` work over;
- the instances of its own types.

Everything else goes in a package `std/<name>`, imported where it is used. A package covers one topic, named as Go would name it: the type it defines (`option`, `fin`), or the subject (`order`, `nat`, `set`). Lemmas about a type of the prelude go in the package for that type (`std/bool`, `std/prod`, `std/strings`, `std/list`), not in the prelude.

A package starts with a comment `// Package name …` that says what it holds, and declares its shared implicit parameters once, in a `var` block (spec §6.4).

## Naming

Names follow the prelude and Lean's Mathlib, in CamelCase:
- **Types and functions** are nouns or verbs as in Go: `Option`, `Length`, `Append`, `GetD`.
- **A theorem names what it states,** from left to right: the functions of its left side, then a word for the relation or the right side. `LengthAppend` is `xs.Append(ys).Length() == xs.Length() + ys.Length()`; `MapMap` composes two maps; `AppendNil` drops `Nil`.
- **Standard words:** `Comm`, `Assoc`, `Refl`, `Symm`, `Trans`, `Antisymm`, `Distrib`, `Left` and `Right` for the side, `Zero`, `One`, `Nil`, `Le`, `Lt`, `Pos` (`0 < n`), `Ne`, `Eq`, `Iff`, `Ext` for extensionality, and `Self` when an argument repeats (`DvdSelf`).
- **`XOfY`** concludes `X` from a hypothesis `Y`: `MemOfMemAppend`, `LtOfLe`.
- **Receivers.** Definitions and lemmas about a type are its methods (spec §6.5), with the main value as receiver: `func (xs List[A]) Length()`, `theorem (xs List[A]) LengthAppend(ys List[A])`. A lemma whose subject is a hypothesis may take it as receiver: `h.Symm()`.
- **Exported** names start with a capital. Helpers and tests that other packages need not see start with a lowercase letter.

## `@simp`

Tag a lemma `@simp` (spec §6.10) when it rewrites towards a simpler form that every user would want:
- an equation whose right side has fewer function symbols or is a normal form: `AppendNil`, `LengthAppend`, `MapMap`, `GetDSome`;
- a constructor computing through a function: `LengthCons`, `IsSomeNone`;
- a proposition that holds outright, or a negation: `MemNil` as `!Mem(…, Nil)`.

Do not tag:
- commutativity and similar laws, which loop (`AddComm`);
- equations that make a term larger, or that unfold a definition in general (use `unfold`);
- lemmas with hypotheses that `simp` cannot discharge from the context.

A package's `@simp` set holds its own lemmas and those of its imports. Test each package's set on goals built from its functions, so that `simp` neither loops nor stalls.

## Arithmetic in proofs

Leave arithmetic to the tactics: `omega` for linear facts over `Nat` and `Int`, `ring` for equations of commutative (semi)rings, `linarith` for linear facts over ordered fields, and `simp`, which normalizes sums. Do steps by hand only where they cannot:
- in the prelude's laws of `Nat` and `Int`, on which `omega` and `ring` are built;
- in `std/algebra`'s monoids and groups, which need not be commutative;
- where an equation follows from hypotheses by more than linear combination, as `std/rat`'s cross products: rewrite by the hypotheses between `ring` steps, in a `calc`.

## Axioms

Packages are constructive and use no axioms, except:

| Package | Axioms | Why |
|:---|:---|:---|
| `std/logic` | `Propext`, `Quot.Sound` | it declares `Propext` |
| `std/classical` | `Choice`, `Propext`, `Quot.Sound` | it declares `Choice`, and proves excluded middle from it |
| `std/set` | `Propext`, `Quot.Sound` | set extensionality |

The prelude's `Funext` depends on `Quot.Sound`, and so does a proof that uses it, as one by `funext` or by `simp` in the body of a function literal: a package that allows no axiom cannot.

A new axiom needs a reason in this table, and an entry in `allowed` in `std_test.go`.

## Testing

- `go test ./std` checks each package with its imports: no errors, no `sorry`, and no axioms but those `allowed` lists.
- `goproof check std/...` checks the whole library, as `make check` does.
- Each package has examples that use its main lemmas, in `examples/` or `elab/testdata/`, so that a change in a statement shows up where it is used.
- Format with `goproof fmt`; `make lint` checks that `std` is formatted.
