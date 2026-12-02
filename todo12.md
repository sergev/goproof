# M12: List literals — tasks

M12 adds literals for lists, in the form of Go's composite literals:

```go
List[Nat]{1, 2, 3}                // Cons(1, Cons(2, Cons(3, Nil)))
List{1, 2, 3}                     // the element type inferred
func f() List[Nat] { {1, 2, 3} } // the type left out when expected
List[Nat]{}                       // Nil

switch xs {
case {}:     0                    // Nil
case {x}:    x                    // Cons(x, Nil)
case {x, y}: x + y                // Cons(x, Cons(y, Nil))
default:     0
}
```

This is not the M12 of Roadmap.md; T1 renumbers the roadmap's milestones.

Design decisions:
- **Notation only.** A list literal is elaborated to `List.Cons` and `List.Nil`. The kernel, `doc/core.asdl`, the parser, the AST, and the formatter do not change: `CompositeLit` and `AnonPat` already have the syntax.
- **Only `List`.** No class for other types to accept literals. One can be added later.
- **The rule of composite literals is extended (§5.9).** Today a composite literal builds a type with a single constructor. For the type `List`, it now lists the elements instead. The rule depends only on the type, typed or expected, so there is no ambiguity. Extra elements of a literal with a single constructor still nest into the last field. Lists of lists nest naturally: `List[List[Nat]]{{1, 2}, {}}`.
- **No keys.** `List[Nat]{x: 1}` is an error.
- **Patterns match an exact length.** `{p1, …, pn}` against a list is `Cons(p1, … Cons(pn, Nil))`. There is no pattern for "the rest", since `Cons(x, rest)` says that.
- **Output can be pasted back as input.** `#eval` prints lists as `{1, 2, 3}` instead of `[1, 2, 3]`. `#reduce` and `#check` print core terms, and keep `List.Cons(…)`.

Do the tasks in order. Each one ends with something tested.

## T1. Specification
- [x] Spec §5.9: list literals, typed, with the element type inferred, and with the type left out; the empty literal; no keys; nesting.
- [x] Spec §5.11: list patterns. §6.11: `#eval` prints lists as `{a, b, c}`. Appendix A, rules outside the EBNF: a composite literal is either a single-constructor type or a `List`. Appendix C: Go's `[]int{1, 2}`, and Lean's `[1, 2]`.
- [x] `doc/grammar.asdl`: the comments on `CompositeLit` and `AnonPat`. Validate it.
- [x] Roadmap.md: add list literals as done, and renumber M12–M16 to M13–M17. CLAUDE.md: update the milestone range.
- Done when: `TestSpecification` passes, with the new examples marked `<!-- fragment -->` until the tasks that implement them are done.

## T2. Typed list literals
- [x] `compositeLit` (`elab/ops.go`): when the literal's type is `List[A]` after whnf, elaborate the elements against `A`, and build `Cons(e1, … Cons(en, Nil))` from the right, with the universe level of `A`. `List{…}`, with the parameter left out, infers `A` from the elements, through `literalType`.
- [x] Errors:
  - a keyed element;
  - an element of the wrong type, at the element;
  - `List{}` with no element and no expected type: the element type cannot be inferred.
- [x] Check the dependency walk (`order.go`) and termination (`wellfounded.go`): they treat `CompositeLit` already, so a recursive call inside a list literal is found.
- Done when: `elab/testdata/listlit.gp` checks literals of `Nat`, `Bool`, `String`, `Expr`-like inductive types, lists of lists, and a recursive call inside a literal. The errors are in `examples/testdata/errors/listlit.gp`, added to `errorcheck_test.go`.

## T3. Literals with the type left out
- [x] `{e1, …}` with an expected type `List[A]`, as `List[A]{e1, …}`. With an expected type that is still a metavariable, postpone as for other literals.
- [x] Nested: `List[List[Nat]]{{1, 2}, {}}`, and a list literal as an element of a structure literal and the other way round.
- [x] Arguments, results, `if` branches, `switch` bodies, and `exists` witnesses: wherever an expected type reaches the literal.
- Done when: test files cover each position, and a literal with no expected type is an error, as today.

## T4. List patterns
- [x] `AnonPat` (`elab/switch.go`) against a scrutinee of type `List[A]`: expand `{p1, …, pn}` to `Cons(p1, … Cons(pn, Nil))` before the case tree is built, so exhaustiveness, redundancy, and equations (`f.Eq1`, …) work unchanged.
- [x] Nested patterns inside elements (`{Num(x), _}`), alternatives (`case {x} | {x, _}:`), and several scrutinees.
- [x] A recursive function mixing list patterns with `Cons(_, t)`: its recursion is structural, and its equations are generated. (Elements bound by a list pattern are not lists, so no recursion goes through them.)
- [x] Destructuring `x, y := xs` on a list is not exhaustive: report it as for other types. Intro patterns do not match lists.
- Done when: test files cover patterns of length 0 to 3, nesting, the missing-case and redundant-case errors, and the equations of a function defined by list patterns.

## T5. Output
- [x] `#eval` (`elab/directive.go`) prints lists as `{a, b, c}`, and the empty list as `{}`.
- [x] Regenerate the `.out` files (`go test ./elab -update`) and review the diff. Update the expected outputs in the spec, `doc/Tutorial.md`, and `examples/`.
- Done when: every `#eval` of a list in the repository prints the new form, and its output, pasted back with the expected type, checks.

## T6. Use the literals
- [x] `doc/Tutorial.md`: introduce list literals in §6.6, and use them in examples where they read better (`#eval` arguments, tests of `run`).
- [x] `examples/` and `std/`: replace chains of `Cons` on literal elements by literals. Leave `Cons(x, rest)` patterns and recursive definitions alone.
- [x] `doc/Terminology.md`: no new word is expected; check.
- Done when: `goproof check std/...` and the examples pass with no `sorry`, and `goproof fmt -l examples std` prints nothing.

## T7. Review
- [x] Fuzz `FuzzCheck` (`./elab/`) and `FuzzFormat` (`./format/`) for 3 minutes each, with list literals in the seed corpus, under the usual limits.
- [x] `go vet ./...`, and `go test ./...` under `ulimit -v` and a `timeout`.
- [x] Re-read the spec sections against the implementation. Check `doc/*.asdl` with `scripts/validate_asdl.py`.
- [x] `make -C doc`: the spec and the tutorial build.
- Done when: all pass, and this file's tasks are checked.
