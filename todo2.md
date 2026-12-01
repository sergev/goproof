# M2: Kernel — tasks

M2 builds the trusted kernel in Go: the package `kernel/`. It implements the core language of [doc/spec.md](doc/spec.md) §8: terms, universe levels, the environment, type inference, reduction, definitional equality, inductive types with their eliminators, and quotients. There is no parser yet, so the kernel is tested from Go with terms built by hand.

The kernel is the whole trust base, so keep it small: about 3–5k lines of Go, excluding tests. Do the tasks in order. Each one ends with something tested.

## T1. Module setup
- [x] Create the Go module `goproof` (`go.mod`), with the package `kernel/` and a `kernel/doc.go` describing what the kernel trusts (spec §8.8).
- [x] Choose the minimum Go version. The kernel uses only the standard library; `math/big` is needed for natural number literals.
- [x] Make `go build ./...`, `go vet ./...`, and `go test ./...` pass on the empty package.
- Done when: the module builds and an empty test runs.

## T2. Names
- [x] Represent fully qualified names: an import path followed by name components, as in `"std/nat".Nat.Succ` (spec §8.9).
- [x] Intern names so they compare by pointer, and give them a stable string form for printing and errors.
- Done when: names are constructed, compared, and printed in unit tests.

## T3. Universe levels
- [x] Represent levels: `0`, `ℓ+1`, `max`, `imax`, and level parameters (spec §8.1).
- [x] Substitute level parameters, and detect undeclared ones.
- [x] Normalize levels, and decide equality and `≤` between them, including the `imax` rule (`imax(u, 0) = 0`). Follow the algorithm of the Lean 4 kernel.
- [x] Test the laws: `max` is associative, commutative, and idempotent; `imax(u, v+1) = max(u, v+1)`; `u ≤ max(u, v)`; and cases where `imax` must not be simplified.
- Done when: level equality and `≤` pass a table of hand-written cases.

## T4. Terms
- [x] Represent terms: `Sort`, constants with level arguments, bound variables as de Bruijn indices, free (local) variables, application, `λ`, `Π`, `let`, natural number and string literals, and projections (spec §8.1).
- [x] Keep binder names and binder kinds (explicit, implicit, instance) for printing only. The kernel ignores them (spec §8.1).
- [x] Cache per term: a hash, the range of loose bound variables, and whether it has free variables or level parameters. Decide whether to hash-cons terms. Decided: no. Terms are compared by cached hash and structure, and traversals cache shared subterms.
- [x] Implement the basic operations: instantiate bound variables, abstract free variables, lift and lower indices, substitute level parameters.
- [x] Write a printer for core terms, for debugging and error messages.
- Done when: the operations pass unit tests, including capture-avoidance cases.

## T5. Term builder for tests
- [x] Write a small Go DSL for building terms and declarations by hand, with named binders converted to de Bruijn indices. For example: `Pi("n", Nat, Eq(App(add, n, zero), n))`.
- [x] Build a test prelude with it: `Nat`, `Eq`, `True`, `False`, `And`, `Or`, `Exists`, `Bool`, and a few functions such as `add`.
- Done when: the test prelude can be built, and printed in readable form.

## T6. Environment and declarations
- [x] Represent declarations, each with a name and level parameters: axiom, definition (with a height, for lazy unfolding), theorem, inductive group, and the quotient primitives (spec §8.2).
- [x] Make adding a declaration the only way into the environment, and only after it has been checked. There is no unchecked path (CLAUDE.md, trust boundary).
- [x] Check the general conditions for every declaration: no free variables, no undeclared level parameters, no duplicate names, only existing constants referenced.
- [x] Represent local contexts for type checking under binders.
- Done when: axioms and non-recursive definitions can be added, and invalid ones are rejected.

## T7. Type inference
- [x] Infer the type of every term form, with the rules of spec §8.3, including `imax` for `Π` and level instantiation for constants.
- [x] Check a definition's value against its declared type, using definitional equality (T9).
- [x] Provide a fast "infer only" mode for terms already known to be well-typed, as Lean does.
- [x] Report errors with the offending term, its context, and the expected and actual types, so the elaborator can turn them into diagnostics (spec Appendix B).
- Done when: the test prelude's definitions type-check, and ill-typed terms are rejected with clear errors.

## T8. Reduction
- [x] Implement weak head normalization with β, δ, ζ, and projection reduction (spec §8.3).
- [x] Natural number literals:
  - **Representation.** Literals use `math/big`.
  - **Constructors.** A literal is definitionally `Succ(…Succ(Zero))`, and conversion happens lazily, only when matched.
  - **Arithmetic.** The kernel computes `+`, `-`, `*`, `/`, `%`, `==`, and `<=` on literals directly, recognizing the prelude's functions by name.
- [x] Add a full normalizer for `#reduce`.
- [x] Cache weak head normal forms.
- Done when: `add(2, 3)` reduces to `5`, and large literal arithmetic is fast. Literal tests are in T11 (`kernel/rec_test.go`).

## T9. Definitional equality
- [x] Implement the equality check of spec §8.3:
  - quick structural and pointer checks;
  - sorts, compared by level equality;
  - binders;
  - weak head normalization;
  - lazy δ-unfolding, by definition height;
  - η for functions, and η for structures;
  - proof irrelevance;
  - literals against constructor applications.
- [x] Cache successful and failed comparisons.
- [x] Never unfold theorems (spec §8.2).
- Done when: a table of equal and unequal pairs passes, including η and proof-irrelevance cases.

## T10. Inductive types
- [x] Check an inductive group (spec §8.4):
  - the type formers are well-formed, and all have the same parameters;
  - every constructor ends in the type applied to its unchanged parameters;
  - occurrences of the group's types are strictly positive, and there are no nested occurrences (spec §6.7.2);
  - field universes are no larger than the type's universe, unless the type is in `Prop`.
- [x] Support mutual groups, and indices that differ by constructor.
- [x] Add the types and constructors to the environment.
- Done when: `Nat`, `List`, `Vec`, `Eq`, and the mutual `Even`/`Odd` are accepted. Non-positive, nested, and universe-violating definitions are rejected (the kernel cases of `examples/errors/inductive.gp` and `universe.gp`).

## T11. Eliminators
- [x] Generate `T.Rec` for each type of a group: motives, one minor premise per constructor with induction hypotheses for recursive fields, indices, and the major premise. For a mutual group, generate joint motives.
- [x] Apply the elimination restriction for `Prop`, which allows large elimination only for subsingletons: `False`, `And`, and `Eq` qualify; `Or` and `Exists` do not (spec §8.4).
- [x] Implement ι-reduction: `T.Rec` applied to a constructor, including a literal standing for `Zero` or `Succ`.
- [x] Decide whether to support K-like reduction for `Eq`-like types, as Lean does. It makes `Eq.Rec` reduce on any proof of `a == a`. Record the decision in the spec. Decided: yes (spec §8.4).
- Done when: `add` written with `Nat.Rec` computes, and the Prop-elimination cases of `examples/errors/elim.gp` are rejected.

## T12. Structures and projections
- [x] Recognize structures: inductive types with one constructor, no indices, and not recursive.
- [x] Type the projection term `x.i`, and reduce it on a constructor application.
- [x] Use structure η in definitional equality (T9).
- [x] Forbid projections out of a `Prop` structure into data, following the elimination rule.
- Done when: projections of `And` and of a dependent pair type-check and reduce, and `x` equals `Mk(x.1, x.2)`.

## T13. Quotients
- [x] Add the quotient primitives `Quot`, `Quot.Mk`, `Quot.Lift`, `Quot.Ind`, and the axiom `Quot.Sound`, once `Eq` exists (spec §8.4, §8.7).
- [x] Implement the reduction `Quot.Lift(f, h)(Quot.Mk(r, a))` to `f(a)`.
- Done when: function extensionality can be proved from `Quot.Sound` with hand-built terms, and the kernel accepts the proof.

## T14. String literals
- [x] Decide the prelude's representation of `String` and `Char`, for example a structure around a list of characters, as in Lean. Decided: as in Lean (spec §6.13, §8.3).
- [x] Give string literals their type, and convert them to constructor form when matched.
- Done when: a string literal type-checks and its first character can be computed by reduction.

## T15. Testing and hardening
- [x] Prove a few theorems with hand-built terms: commutativity of `add`, `ReverseReverse` from `examples/list.gp`, and a mutual induction from `examples/parity.gp`.
- [x] Turn every kernel rejection case into a Go test that must fail with the right error:
  - `Type : Type`;
  - non-positivity;
  - field universes;
  - Prop elimination;
  - an ill-typed application;
  - an undeclared level parameter.
- [x] Fuzz the kernel with random terms. It must never panic, and must never accept a term whose inferred type is not itself well-typed.
- [x] Benchmark type checking of a proof that relies on deep δ-unfolding and literal arithmetic.
- Done when: `go test ./kernel/...` passes, and fuzzing runs for several minutes without failures.

## T16. Review
- [x] Measure the kernel's size, excluding tests, against the 3–5k line target. Move anything that is not needed for soundness out of `kernel/`.
- [x] Audit the trust boundary: no exported way to add unchecked declarations, and no panics on bad input.
- [x] Bring the spec in line with what was built, including any decisions made in T3–T14, and update `Roadmap.md` and `CLAUDE.md`.
- Done when: the kernel, the spec, and the documentation agree.
