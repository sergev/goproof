# M4: Basic elaborator — tasks

M4 builds the first elaborator. It translates the AST of one package into core terms and adds them to the kernel environment, one declaration group at a time. Every declaration is checked by the kernel (spec §8). The result is `goproof check` on simple files: explicit terms, definitions, theorems proved by a term, and inductive types and structures, on top of a minimal prelude.

The elaborator lives in the new package `elab/`, which is not trusted. M4 is *explicit-only*:
- **No term metavariables.** There is no unification. Implicit arguments must be given in brackets. The elaborator fills in only what it can read off directly:
  - level arguments, by matching universes (T5);
  - the type parameters of a constructor, from the expected type (T9);
  - the arguments of built-in syntax, such as the type of `==`, from the inferred type of an operand (T9).
- **Bidirectional checking.** Terms are elaborated against an expected type when one is known. Types are compared by the kernel's definitional equality, through a read-only API (T1).
- **Not yet supported.** Each of these features is reported as an error naming its milestone, as in "switch is not supported yet (M6)", and the declaration is skipped:
  - M5: `var`, holes `_`, omitted implicit arguments, methods (receivers);
  - M6: `switch`, destructuring, recursion;
  - M7: tactics other than a lone `exact e` or `sorry`, and `proof { }`;
  - M9: imports;
  - M10: interfaces, instances, embedded fields, `if` (it needs a `Decidable` instance), numerals at types other than `Nat`.

Do the tasks in order. Each one ends with something tested.

## T1. Kernel API for the elaborator
- [x] Export read access to terms and levels: the kind and the parts of each `Expr` (binder name, info, domain, body; function and argument; constant name and levels; and so on), and of each `Level`.
- [x] Export the operations on bound and free variables: abstracting free variables into `Pi`, `Lam`, and `Let`, and instantiating a body.
- [x] Add a `TypeChecker` for open terms: given the level parameters in scope, it infers types, computes weak head normal forms, and decides definitional equality of terms that contain free variables. Internal failures come back as `*Error`, as for the `Add` methods.
- [x] Export what the kernel knows about declarations: for an inductive type, its group, parameter and index counts, constructors, and whether it is a structure; for a constructor, its type, index, and field count; for an eliminator, the position of its motive, minors, and major premise.
- None of this can add a declaration: the `Add` methods stay the only way into the environment.
- Done when: unit tests use each function on the test prelude, and `go test ./kernel` passes. The kernel stays within its size budget (Roadmap §4).

## T2. Printing core terms
- [x] Print core terms in Goproof syntax, for messages and directives:
  - binders as parameter lists, with implicit and instance-implicit ones in brackets;
  - arrows for non-dependent function types;
  - names relative to the current package, and prelude names unqualified;
  - `==`, `&&`, `||`, `!`, `<->`, `exists`, and the `Nat` operators for the prelude constants behind them (§8.5);
  - numerals and string literals.
- [x] Give bound variables fresh names where they would be shadowed.
- Done when: table tests print terms built with the kernel API, and every printed term parses back.

## T3. Packages and declarations
- [x] Create the package `elab/`. The entry point takes the parsed files of one package and a kernel environment, and reports to a `diag.List`.
- [x] Check that all files have the same package clause. Until M9 defines import paths, kernel names (§8.9) use the package name as the path.
- [x] Collect the top-level declarations into the package block (§6.2), with their namespaces: constructors, eliminators, and fields under their type. Report a redeclaration at the later declaration.
- [x] Check attributes (§6.10): `@simp` only on theorems, `@priority(n)` only on instances, and anything else is unknown.
- [x] Report the features listed above under "Not yet supported", with their milestones.
- [x] Warn about confusable identifiers (§4.4.1, rule 2), using `syntax.Skeleton`: top-level names, parameters, and local names, across all files, in file name order.
- Done when: tests cover redeclarations, attributes, and the look-alike cases of `examples/errors/lookalike.gp`.

## T4. Dependency order
- [x] Find the references of each declaration in its signature and its body: identifiers and selector prefixes that resolve to package declarations, taking local shadowing into account.
- [x] Compute the strongly connected components, and order them so that each group comes after the groups it uses (§6.2). Among independent groups, keep source order, so that diagnostics are stable.
- [x] Classify each group:
  - a recursive group of type declarations is a mutual inductive group (T7);
  - a recursive group of functions or theorems is reported: "recursion is not supported yet (M6)";
  - a group that mixes types with functions, or contains an axiom, is an error.

  Report a group's errors at its first declaration in source order (Appendix B).
- [x] Skip a group, without further errors, when a group it depends on failed.
- Done when: tests check the order and the group errors, including the cycle of `examples/errors/inductive.gp`.

## T5. Terms
- [x] Keep a local context of free variables, with source names for messages. Resolve names in the order of §5.1: locals, then the package, then the prelude. Report an undefined name as "undefined: x".
- [x] Elaborate universes and levels (§5.2). Bracket parameters of type `Level` become level parameters of the declaration.
- [x] Elaborate function types, `forall`, arrows, and function literals (§5.3–§5.5). Parameter and result types of a literal may be left out when the expected type is a function type.
- [x] Elaborate application (§5.6):
  - explicit arguments, partial application, and `f()` as `f`;
  - bracket arguments, positional (skipping level parameters) or keyed (implicit, level, and named instance parameters);
  - a missing implicit argument is an error that names the parameter: "cannot infer A".
- [x] Infer the level arguments of a constant. Give each omitted level parameter a level variable, and solve it when an argument whose binder type is a universe `Sort(ℓ)` has the type `Sort(ℓ')`: match `u + k` against `ℓ'`. A level that is still unknown is an error that suggests a keyed argument (§5.2).
- [x] Elaborate conversion `T(e)`: check `e` against `T`, with no coercions. Report "cannot convert" and "one argument" (§5.6).
- [x] Elaborate blocks (§5.10): `x := e`, `var x T = e`, and several names at once, as `let`.
- [x] Elaborate `sorry` as `SorryAx` at the expected type, with a warning (§5.13).
- [x] Report a type mismatch at the smallest responsible expression, with `expected` and `found` notes (Appendix B).
- Done when: tests elaborate terms in a hand-built environment and compare the printed core terms, and the mismatch errors show the right positions and notes.

## T6. Functions, theorems, and axioms
- [x] Elaborate signatures: bracket and ordinary parameters become leading `Π` binders, with their binder info.
- [x] `func` (§6.5): elaborate the body against the result type and add a definition. If the result type is a proposition, report "use theorem".
- [x] `theorem` (§6.6): the statement must be a proposition. Until M7, the body must be a lone `exact e` or `sorry`. Add a theorem.
- [x] `axiom`: add an axiom.
- [x] Type aliases (§6.7.1): add a definition, and unfold it in the elaborator wherever it is used.
- [x] If the kernel rejects a declaration, report it at the declaration as an internal error. That is a bug in the elaborator, since it checks every term first.
- Done when: test files with definitions, theorems, axioms, and aliases check, and the cases of `examples/errors/types.gp` for theorems and functions are reported.

## T7. Inductive types and structures
- [x] Elaborate inductive types (§6.7.2):
  - bracket parameters, and indices in the header;
  - constructors with fields, their own bracket parameters, and result types, which are required when there are indices;
  - index names used in a constructor become its implicit parameters, in order of declaration;
  - the type's parameters become implicit parameters of each constructor.
- [x] Infer the universe when it is not given: the smallest `Type(u)` that holds every field. A type is in `Prop` only if `Prop` is written.
- [x] Add mutual groups (T4) together, after checking that their parameters are the same and their universes are equal.
- [x] Elaborate structures (§6.7.3), without embedded fields: one constructor `T.Mk`, with dependent fields and proof fields.
- [x] Register constructors, eliminators (`T.Rec`), and fields in the type's namespace.
- [x] Map the kernel's errors about an inductive group to the responsible constructor, by the kernel's `Error.Decl`: positivity, nested occurrences, and universes.
- Done when: test files with `List`, `Vec`, `Even`, mutual types, and structures check, and the cases of `examples/errors/inductive.gp` and `universe.gp` are reported.

## T8. The prelude
- [x] Write `std/prelude` in Goproof (§6.13), limited to what M4 can elaborate:
  - `True`, `False`, `Eq`, `And`, `Or`, `Not`, `Iff`, `Exists`, `Nonempty`, `Decidable`;
  - `List`, `Char` with `Char.OfNat`, `String`;
  - `Prod`, `Sigma`, `ULift`;
  - `and`, `or`, `not` on `Bool`, written with `Bool.Rec`;
  - `SorryAx`.

  The order on `Nat` needs no declaration: `a <= b` is `Nat.Ble(a, b) == true` (T9), which the kernel decides on literals.

  The interfaces of §6.13, and `Ite`, `Dite`, and `WellFounded`, come with their milestones.
- [x] Embed it in the binary with `go:embed`, and elaborate it before the user's package, as the universe block.
- [x] Bring the kernel's built-in declarations into the prelude's scope: `Nat` and `Bool` (`InitNat`) first, string literals (`InitString`) after `String`, and quotients (`AddQuot`) after `Eq`.
- Done when: the prelude checks with no diagnostics, and its constants have the types the kernel expects.

## T9. Operators, literals, and composite literals
- [x] Elaborate the logical operators (§5.7, §8.5): `==`, `!=`, `&&`, `||`, `!`, `->`, and `<->`. The type and level of `Eq` come from the inferred type of an operand: the left operand first, or the right one if the left needs an expected type. Convert a `Bool` operand `b` to `b == true`. Report a non-proposition operand: "not a proposition".
- [x] Elaborate the arithmetic and comparison operators on `Nat`, with the kernel's operations: `a <= b` is `Nat.Ble(a, b) == true`, and `a < b` is `Nat.Ble(a + 1, b) == true`. Other types need interfaces (M10).
- [x] Elaborate literals (§5.8): integers as `Nat`, characters as `Char.OfNat(n)`, and strings as kernel string literals.
- [x] Elaborate selectors (§5.1): `T.c` in a type's namespace, and field projections `x.f` of a structure, including single-constructor inductive types with named fields.
- [x] Elaborate composite literals (§5.9): positional and keyed elements, the anonymous form with an expected type, and extra elements nested into the last field.
- [x] Resolve an unqualified constructor by the expected type (§5.1, rule 5), and take the type's parameters from the expected type.
- Done when: test files using each operator, literal, and selector form check, and the operator and conversion cases of `examples/errors/types.gp` are reported.

## T10. Directives
- [x] Run directives after the whole package has been checked, in file order, with output on standard output (§6.11).
- [x] `#check e` prints the type of `e`. For the bare name of a declaration, it prints the signature, with implicit and level parameters.
- [x] `#reduce e` prints the kernel's normal form, and `#eval e` prints closed values of `Nat`, `Bool`, `List`, and `String` as values.
- [x] `#print name` prints a declaration, and `#axioms name` lists the axioms it depends on, through all the declarations it uses, including `SorryAx`.
- Done when: golden tests in `elab/testdata` show the output of each directive.

## T11. `goproof check`
- [x] Run the elaborator from `goproof check` when the files parse without errors. Print directive output to standard output, and diagnostics to standard error.
- [x] Sort the negative examples by milestone, so that each file of `examples/errors/` belongs to one milestone:
  - In `universe.gp`, give `A` explicitly: `#check id[u: 0, A: Nat]`.
  - Move the `var` cases of `names.gp` to `implicit.gp` (M5), its unused import to a new file for M9, the destructuring case of `types.gp` to `switch.gp` (M6), and its `if` case to `instances.gp` (M10).
  - `elim.gp` needs `switch` and destructuring, so it belongs to M6.

  Then add `lookalike.gp`, `names.gp`, `types.gp`, `universe.gp`, `inductive.gp`, and `sorry.gp` to the files of `TestErrorCheck`, and update the table in `examples/errors/README.md`.
- [x] Add positive test files in `elab/testdata` that check with no diagnostics: explicit versions of parts of `examples/`, such as `Eq.Symm` by `Eq.Rec`, `add` by `Nat.Rec`, and `Vec` with its constructors.
- [x] Add `FuzzCheck` over parsing and elaboration. Inputs come from the test files and the examples. A panic is a failure, and so is a kernel rejection of a term that the elaborator accepted.
- Done when: `goproof check` passes the positive files, `TestErrorCheck` passes on the M4 files, and a limited fuzz run (CLAUDE.md) finds nothing.

## T12. Review
- [ ] Review `elab/` against spec §5, §6, and §8.5, and record in `Roadmap.md` what M4 moved:
  - mutual inductive types are now M4 (M6 keeps mutual recursion);
  - methods are M5;
  - `if` is M10.
- [ ] Update `CLAUDE.md` with the layout of `elab/`, and `doc/spec.md` wherever M4 settled a question it leaves open.
- Done when: `go vet ./...` and `go test ./...` pass, and the documents agree with the code.
