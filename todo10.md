# M10: Classes, structures, and notation — tasks

M10 adds type classes. Interfaces become classes (§6.7.4), instances are declared and resolved (§6.8), and the operators, numerals, conversions, and `if` dispatch through classes of the prelude (§5.6–§5.11). Structures gain embedding, with merged common ancestors (§6.7.3). With them come the algebraic hierarchy, and operators and numerals for `Int`.

Design decisions:
- **Classes are structures.** An interface is a structure whose constructor and projections the kernel checks as for any `struct`, marked as a class for the elaborator. Its members are package-level names that take the instance as an instance-implicit argument (binder info `BInstImplicit`). The kernel ignores the marking.
- **Instance resolution.**
  - It is a depth-first search with backtracking, like Lean's before tabling.
  - It takes candidates in the order of §6.8: priority, specificity, the downstream package first, declared before derived.
  - Instance parameters are resolved recursively, to a depth of 32.
  - Results are cached per declaration.
  - An instance-implicit argument becomes a metavariable that waits for its type's arguments to be known, then is synthesized, as Lean's pending instance problems are.
- **`Nat` keeps its built-in operators.** On `Nat`, `+`, `*`, `<`, numerals, and the others still elaborate to the kernel's `Nat` functions directly, so that the proofs and the unifier's handling of `Nat` stay as they are. The prelude's instances for `Nat` are defined as those functions, so the two paths are definitionally equal. Every other type goes through the classes.
- **Coercions only at conversions.** A coercion is inserted where `T(e)` asks for one (§5.6), through the class `Coe`, not silently at every mismatch.
- **Embedding by storage.** An embedded structure is a field named after its type. Promotion and the merging of common ancestors are elaborator work: a merged parent is rebuilt from the fields by a generated function.

Do the tasks in order. Each one ends with something tested.

## T1. Structure embedding
- [x] Embedded fields (§6.7.3): a field named after its type, and the promotion of its fields to selectors.
- [x] Merging of common ancestors. Lay the storage out as the spec says, and generate the function that rebuilds a merged parent, as `x.CommSemigroup`.
- [x] Composite literals with embedded names, and with the remaining fields of a merged parent.
- [x] Report two different structures that contribute fields of the same name, at the declaration.
- Done when: test files build and use the `Semigroup`/`Monoid`/`CommMonoid` shape as structures, and the clash of examples/errors/instances.gp is reported.

## T2. Interfaces as classes
- [x] Elaborate an interface into a structure marked as a class, with members:
  - of the form `m(params) R` or `m T`;
  - that mention earlier members and embedded members.
- [x] Members are package-level names, and also `I.m`. Two interfaces of a package may not declare the same member (§6.7.4). Remove the M10 error for interfaces.
- [x] Instance-implicit parameters: `[x Monoid[M]]` when the type is a class, the shorthand `[M Monoid]` (§5.3), and `var [M Monoid]` (§6.4).
- [x] Inserting an instance-implicit argument creates a pending instance problem. Until T4 solves them, an argument given explicitly, keyed, is the only way.
- Done when: test files declare the hierarchy as interfaces and use members with explicit instances.

## T3. Instance declarations
- [x] `instance Name[params] Type {…}` (§6.8): a definition whose type is a class applied to arguments. Its members are given as in a composite literal. An instance is usable by its name. Remove the M10 error for instances.
- [x] Register instances in the package. Carry them through imports, and through the cache's view.
- [x] Report a type that is not a class, and two declared instances of one package that overlap with equal priority, at the later one (§6.8).
- [x] `@priority(n)`.
- Done when: the instances of examples/monoid.gp check, and the overlap is reported.

## T4. Instance resolution
- [x] Solve pending instance problems once their types have no metavariables in the class's parameters, and at the latest at the end of the declaration.
- [x] Candidates:
  - instance parameters in scope;
  - declared instances of the package and of its imports, transitively;
  - derived instances, by projection through embedding.
- [x] Order the candidates as in §6.8. Report:
  - ambiguity between unrelated packages, naming both instances;
  - an instance that cannot be found, with the goal;
  - a search that exceeds the depth limit.
- [x] Generic instances with instance parameters, as `ListMonoid[A Type]`, and generic definitions over `[M Monoid]`, as `npow`.
- Done when: examples/monoid.gp's definitions and lemmas check without explicit instances, and the errors are tested.

## T5. Operators and numerals
- [x] Declare in the prelude the classes `Add`, `Sub`, `Mul`, `Div`, `Mod`, `Pow`, `Neg`, `LT`, `LE`, and `OfNat` (§6.13). Declare the instances for `Nat`, defined as the built-in functions.
- [x] Elaborate the arithmetic and comparison operators through the classes for types other than `Nat`, and `>` and `>=` as flipped `<` and `<=` (§5.7).
- [x] Elaborate numerals at a type other than `Nat` through `OfNat` (§5.8, §8.5).
- [x] Declare the `Int` instances in the prelude: arithmetic, comparisons, and numerals. Update `std/int` to state its laws with operators.
- [x] The printer shows class members applied to instances as the operators.
- Done when: `std/int` states `a + b == b + a` for integers and checks, and `#eval` of integer expressions with operators computes.

## T6. Coercions
- [x] The class `Coe` in the prelude, and the coercion `Nat` to `Int`.
- [x] A conversion `T(e)` whose `e` does not have type `T` inserts a coercion found by instance resolution (§5.6). Report a conversion without a coercion (examples/errors/types.gp).
- Done when: `Int(n)` checks for `n Nat`, and the error is reported.

## T7. Decidability and `if`
- [ ] Declare `Ite` and `Dite` in the prelude, with the `Decidable` instances:
  - for `==`, `<`, and `<=` on `Nat` and `Int`;
  - for `Bool` conditions;
  - for `&&`, `||`, `!`, `<->`, `True`, and `False` of decidable propositions.
- [ ] Elaborate `if c {…} else {…}` and `if h := c {…} else {…}` (§5.11). Remove the M10 error for `if`.
- [ ] `decide(P)` uses the instance (§5.7).
- [ ] Report an undecidable condition (examples/errors/instances.gp).
- Done when: functions with `if` evaluate, proofs about them check by `cases` on the decision, and the error is reported.

## T8. Index notation, `calc`, and measures
- [ ] Index notation `e[i]` through the class `Index` (§5.6), when `e` has no implicit parameters.
- [ ] `calc` chains steps through `Trans` instances (§7.6). The chains of M7 become instances: `==` with any relation, and `<=` and `<` on `Nat` and `Int`. Remove the M10 error of `calc`.
- [ ] `decreasing` measures of any type with a `WellFoundedRelation` instance (§6.9). `Nat` and tuples become instances.
- Done when: a `calc` mixes `<=` and `<` on `Int`, and a `decreasing` clause uses a measure of a user type with an instance.

## T9. Methods on auxiliary types
- [ ] Bind a receiver whose type is an auxiliary type of a nested inductive type of the package, as `func (cs Tree.List[A]) size() Nat`, once its group is checked (§6.7.2).
- [ ] Remove the limitation from §6.7.2.
- Done when: rose trees' `size` is written with methods on `Tree.List`, mutually recursive with `Tree.size`.

## T10. The algebraic hierarchy
- [ ] A package `std/algebra` declares:
  - the classes `Semigroup`, `Monoid`, `CommMonoid`, `Group`, `CommGroup`, `Semiring`, `Ring`, and `CommRing`, with their laws;
  - generic lemmas over them, such as the uniqueness of the unit and `npow`.
- [ ] Instances for `Nat` and `Int` in `std/algebra`, from the laws of `std/nat` and `std/int`.
- Done when: the standard library test passes, and a test uses a generic lemma at `Int`.

## T11. Tests
- [ ] Add examples/errors/instances.gp to the list in cmd/goproof/errorcheck_test.go, and update its README entry.
- [ ] Test files cover every rule of §6.7.3, §6.7.4, and §6.8, and the parts of examples/monoid.gp that need no automation.
- Done when:
  - `go test ./...` passes;
  - the examples are formatted;
  - a limited fuzz run (CLAUDE.md) finds nothing.

## T12. Review
- [ ] Review `elab/` against spec §5.3, §5.6–§5.8, §5.11, §6.7.3–§6.8, §7.6, §6.9, and §8.5.
- [ ] Record in `doc/spec.md`:
  - the built-in path for `Nat`;
  - the search order and the depth limit;
  - the classes of the prelude.
- [ ] Update `Roadmap.md` if M10 moved anything, and `CLAUDE.md` for the new files of `elab/`.
- Done when:
  - `go vet ./...` and `go test ./...` pass;
  - the documents agree with the code.
