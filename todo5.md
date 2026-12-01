# M5: Full elaborator — tasks

M5 turns the explicit-only elaborator of M4 into a full one. Omitted arguments become *metavariables*, which unification solves, so implicit arguments, holes, and binder types can be left out. M5 also adds package-level `var` declarations and methods, and improves error messages.

Design decisions:
- **Metavariables live in the elaborator.** The kernel gets no new term kind.
  - A metavariable is a free variable marked by the elaborator, with its type, its local context, and an assignment table. The kernel's reduction treats it as a stuck free variable.
  - The elaborator instantiates all assignments before a term reaches an `Add` method. A term that still contains a metavariable is an error at the declaration, never a kernel rejection.
- **Unification is in the elaborator.** It handles metavariables itself, and asks the kernel for reduction and for definitional equality of terms without metavariables (T1).
- **Levels.** M4's level variables become level metavariables, solved by the same unifier.
- **Not yet supported.** These stay as in M4: `switch`, destructuring, and recursion (M6); tactics (M7); imports (M9); interfaces, instances, coercions, `if`, and operators on types other than `Nat` (M10). Instance-implicit parameters, including `var [M Monoid]`, also wait for M10.

Do the tasks in order. Each one ends with something tested.

## T1. Kernel API for unification
- [ ] Export what lazy δ-unfolding needs: weak head normal form without δ (`whnfCore`), one δ-step of the head (`unfold`), and the height of a definition.
- [ ] Nothing else changes in the kernel. The `Add` methods stay the only way into the environment.
- Done when: unit tests use each function on the test prelude, and `go test ./kernel` passes.

## T2. Metavariables
- [ ] Represent term metavariables: a type, a local context, an optional assignment, and the source position and name of what created them, for messages ("the implicit argument A of Cons", "the hole", "the type of x").
- [ ] Instantiate assignments in a term, and check whether a term still has unassigned metavariables.
- [ ] Abstract a local out of a term that contains an unassigned metavariable whose context includes the local: replace it by a fresh metavariable applied to the local, so that a later assignment can still mention it.
- [ ] Replace M4's `levelVars` by level metavariables, with assignments and instantiation.
- [ ] Print an unassigned metavariable as `?A`, after the name it was created for.
- Done when: unit tests create, assign, instantiate, and abstract metavariables, and print terms that contain them.

## T3. Unification
- [ ] Unify two terms under the local context:
  - assign a metavariable applied to distinct locals (the pattern fragment), with an occurs check and a scope check;
  - compare rigid heads and their arguments, then unfold definitions lazily by height (T1), as the kernel does;
  - η for functions and structures, and proof irrelevance;
  - defer to the kernel's `IsDefEq` when neither term has metavariables.
- [ ] Unify levels: solve `?u =?= ℓ` and `?u + k =?= ℓ`, and postpone constraints with `max` or `imax` until more is known.
- [ ] Postpone constraints outside the pattern fragment, and retry them whenever a metavariable is assigned. A constraint left at the end of a declaration is an error with both sides as notes.
- Done when: table tests unify terms built with the kernel API, including failures (occurs check, rigid mismatch, escaping locals) and postponed constraints.

## T4. Implicit arguments and holes
- [ ] In an application, insert a fresh metavariable for each implicit parameter that has no bracket argument, and for each positional `_`. Unify the result type with the expected type before elaborating the explicit arguments, so that the expected type informs them.
- [ ] Elaborate a hole `_` as an expression: a fresh metavariable of the expected type, or of a fresh type.
- [ ] Postpone elaboration that needs an expected type when that type is still a metavariable: unqualified constructors, anonymous composite literals, and function literals without parameter types. Resume them when it is assigned, and at the end of the declaration report the ones still waiting, as in M4.
- [ ] Remove M4's special cases that metavariables subsume: `paramsFromExpected`, and the choice of operand that gives the type of `==`.
- [ ] Use metavariables in `ensure` and in the operators: a mismatch is a failed unification.
- Done when: test files call polymorphic functions and constructors without brackets, such as `Cons(1, Nil)`, `Eq.Symm(h)`, and `Refl`, and print the same core terms as M4 did with brackets.

## T5. Inferred binder types
- [ ] Give a parameter without a type a fresh metavariable as its type, in quantifiers (`forall(x) P(x)`, `exists(x) …`) and in function literals (`func(x) { … }`) without an expected function type (§5.4, §5.5).
- [ ] Give a function literal without a result type a metavariable result.
- [ ] Keep rejecting bare names in a function *type*, where they are types (§5.3), and undeclared names anywhere: there are no auto-bound implicits.
- Done when: test files use each form, and the M4 error "inferring the type of x is not supported yet" is gone.

## T6. Declarations with metavariables
- [ ] Elaborate each signature completely before the body, and report its unsolved metavariables there. A body's metavariables cannot change the statement.
- [ ] At the end of a declaration, instantiate everything. Report each unsolved metavariable once, at the position that created it:
  - "cannot infer A" for an implicit argument, naming the parameter;
  - "cannot infer the hole" for `_`;
  - "cannot infer the type of x" for a binder;
  - "cannot determine universe level u of C", with the keyed-argument hint (§5.2).
- [ ] Inductive types: allow metavariables in constructor types and in the inferred universe, and solve them before the group goes to the kernel.
- [ ] Directives: `#check e` accepts unsolved implicit arguments and prints them as `?A`, as Lean does. The other directives need a fully solved term.
- [ ] Assert that no metavariable reaches the kernel: a panic in tests, an internal error otherwise.
- Done when: test files cover each message, and `examples/errors/implicit.gp` reports its first three cases.

## T7. `var` declarations
- [ ] Collect `var` specifications (§6.4): explicit `var x T` and implicit `var [A Type]`, alone or grouped in `var ( … )`. A variable is in scope from its declaration to the end of its file, and a later variable's type may use earlier ones.
- [ ] Resolve names in the order of §5.1, with variables after locals. Count a variable's type as part of the signature of each declaration that includes it, in the dependency order (M4 T4).
- [ ] Include variables in a declaration by the rules of §6.4: mentioned in the signature, or in the type of another included variable. They become leading parameters, in declaration order, with their binder kind.
- [ ] Report a parameter that shadows a variable ("shadows variable B"), and a variable used only in the body ("variable k is used only in the body").
- [ ] Instance variables (`var [M Monoid]`) stay unsupported until M10.
- Done when: test files use variables in functions, theorems, and inductive types, and `examples/errors/implicit.gp` passes in full.

## T8. Methods
- [ ] Elaborate a receiver (§6.5): its type's head constant, after unfolding aliases, gives the namespace, and the receiver becomes the first explicit parameter. Identifiers in the receiver type's bracket arguments that are not in scope become implicit parameters, as in `func (xs List[A]) length() Nat`.
- [ ] Register the method in the type's namespace, with the kernel name `T.f` (§8.9). Report a clash with a constructor, an eliminator, a field, or another method.
- [ ] Elaborate method calls `x.f(…)` as `T.f(x, …)`, after field projections (§5.1, rule 4), with the head type of `x`'s type found by weak head normalization. Method expressions `T.f(x)` work through the namespace.
- [ ] Dependency order: `x.f` refers to the method `T.f` when the head type `T` of `x` is known syntactically, from a parameter, receiver, or variable with a written type. Otherwise it refers to every method named `f` in the package. If this conservative rule makes false recursion common, revisit it.
- Done when: test files declare and call methods on `List`, `Vec`, and a structure, without recursion, and `#check` and `#print` show them.

## T9. Error messages
- [ ] Show types with their metavariables instantiated in `expected` and `found` notes. When the two types print the same, add the parts that differ: implicit arguments or universe levels.
- [ ] Report a type mismatch at the argument that caused it, not at the whole application, when unification fails on an explicit argument.
- [ ] Recover within a declaration: an expression that fails becomes an error term of its expected type, so that independent errors in one declaration are all reported. Errors caused only by an error term are not reported. The declaration is not added to the environment.
- Done when: test files show the notes and several errors in one declaration, and the negative examples of M4 still pass unchanged.

## T10. Tests
- [ ] Rewrite `elab/testdata/examples.gp` without brackets where inference can fill them, and keep a few explicit forms.
- [ ] Add `implicit.gp` to `TestErrorCheck`, and update `examples/errors/README.md`.
- [ ] Add the new test files to the seeds of `FuzzCheck`. Add a fuzz check that every declaration the elaborator accepts has no metavariables left.
- Done when: `go test ./...` passes, and a limited fuzz run (CLAUDE.md) finds nothing.

## T11. Review
- [ ] Review `elab/` against spec §5.1–§5.6, §6.4, §6.5, and §8.5. Record in `doc/spec.md` what M5 settled: how `#check` prints unsolved implicit arguments, and how methods enter the dependency order.
- [ ] Update `Roadmap.md` if M5 moved anything, and `CLAUDE.md` for the metavariables and the new files of `elab/`. Remove "Until M5 there are no metavariables".
- Done when: `go vet ./...` and `go test ./...` pass, and the documents agree with the code.
