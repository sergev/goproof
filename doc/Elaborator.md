# The Goproof Elaborator

This document describes the elaborator of Goproof: the package `elab/`. It says what the elaborator does, how a package flows through it, and how its main parts work: names, terms, metavariables, unification, instances, pattern matching, recursion, and tactics. The language is defined in [Language_Specification.md](Language_Specification.md) ("spec"), and the kernel, which checks everything the elaborator produces, in [Kernel.md](Kernel.md).

## 1. Purpose

The elaborator turns the syntax tree of a package into core terms, and adds them to the kernel's environment. On the way it does all the work that makes the language convenient:

- resolves names, imports, methods, and selectors;
- infers implicit arguments and universe levels, by unification;
- finds instances of classes, and inserts coercions in conversions;
- translates operators, literals, `if`, and `switch`;
- compiles recursion into eliminators;
- runs tactics;
- derives eliminators, equation theorems, and conversions;
- reports errors with source positions.

It is not trusted. Every declaration it makes goes through an `Add` method of the kernel, which checks it again. A bug in the elaborator can reject a good proof or produce a term the kernel rejects, but it cannot make a false statement provable.

The elaborator is about 17,000 lines of Go, in 49 files. The largest parts are tactics (about 3,600 lines), recursion and equations (about 2,500), and pattern matching (about 1,400).

**Input and output.** `Check(fset, files, env, conf, diags)` takes the parsed files of one package, the environment holding the prelude and the imported packages, and a `Config`: the package's import path, the prelude package (`Universe`), the imported packages, and a writer for directives' output. It returns a `Package`, the elaborator's knowledge of the package, and leaves:

- **in `env`**, the package's kernel declarations, checked;
- **in `diags`**, the errors and warnings, with positions;
- **on `Out`**, the output of the package's directives.

## 2. The pipeline

![How a package goes through Check.](figures/elab_pipeline.svg)

`Check` runs these steps, in order:

1. **Package clause.** All files name the same package.
2. **Built-ins.** In the prelude only, the kernel's built-in `Nat`, `Bool`, and their operations are declared as objects, and get their derived constants.
3. **Collect** (`collect.go`). Every top-level declaration becomes an `Object` in the package scope, with its namespace: constructors, fields, members, methods. Duplicates are reported here. A method, `func`, `theorem`, or `axiom` with a receiver, is bound to its receiver type once all types are declared (`bindMethod` in `methods.go`): a type, or an axiom whose type is a sort (`sortAxiom`), judged by its syntax in the package and by its kernel type when imported.
4. **Imports** (`imports.go`). Each file's imports are declared in the file's scope.
5. **Look-alikes** (`lookalike.go`). Confusable identifiers are reported (spec §4.4.1).
6. **Order** (`order.go`). The declarations are split into groups that refer to each other, and the groups are sorted by their dependencies (§4).
7. **Groups.** Each group is checked (`classify`), elaborated (`elabGroup`), and added to the environment, and its `@simp` theorems are registered. A group that uses a failed declaration is skipped without further errors.
8. **Overlaps** (`checkOverlaps`). Declared instances of the package that can match the same goal are reported.
9. **Directives** (`directive.go`), in file order.
10. **Unused imports.**

With `Config.Prev`, the previous check of the package, which the language server passes after an edit, the steps are the same, but declarations that did not change are put back into the environment instead of being checked again, and unchanged proofs are taken over instead of running their tactics (`reuse.go`, doc/Editor.md §5).

## 3. Names and objects

An `Object` is a named entity: a function, theorem, axiom, type, interface, instance, constructor, eliminator, field, or variable. It knows its kind, its kernel name, its position, and its namespace, `Members`, which holds a type's constructors, fields, derived constants, and methods, or a function's equation theorems.

**Scopes.** A name is looked up in this order (spec §5.1): the local scope of the declaration, its variables, the package scope, the names of dot imports, and the universe scope, which is the prelude's package scope. A selector `x.f` tries an imported package, a namespace, a field, an equation, and a method, in that order.

**Kernel names.** Each object has a kernel name: the package's import path, then the namespace path, then its name (spec §8.9). The elaborator maps between source names and kernel names; the kernel sees only the latter.

**Views.** A checked package is summarized by a `View` (`view.go`): its objects, its methods on other packages' types, its nested auxiliary types, its instances, its `@simp` theorems, its `@auto` hints, and its `@forward` rules. Importers use the view to resolve names in the package. The cache stores the view, and `Restore` rebuilds the `Package` from it, without elaborating again (Kernel.md §9).

## 4. Declaration order

Declarations may appear in any order (spec §6.2). `order` builds a graph: a declaration depends on the objects its signature and body mention. A method call `x.f` depends on the method `f` of `x`'s written type, or on every method `f` if the type is not written. Tarjan's algorithm finds the strongly connected components, the *groups*, and emits each after the groups it uses. Declarations are visited in source order, so independent groups keep it. Instances are visited first, so that resolution finds them in declarations that do not precede them by use, then `@simp` theorems, so that `simp` finds them likewise.

A group of several declarations, or one that refers to itself, is *recursive*. `classify` accepts a recursive group only if it is all functions and theorems, or all inductive types.

## 5. Elaborating a declaration

![The life of a function or theorem in the elaborator.](figures/elab_decl.svg)

Each declaration is elaborated by an `elab`: the state of one declaration. It holds the local scope, the metavariables, the postponed problems, the pending instance problems, and a kernel `TypeChecker`. A group of functions and theorems goes through `elabDefs`:

1. **Signatures.** Each member's parameters and result type are elaborated, and `finish` settles them (§7). The variables it mentions are included (spec §6.4). A `func` whose result is a proposition, or a `theorem` whose statement is not, is an error here. The result is a closed type.
2. **Locals for the group.** In a recursive group, each member gets a local, a free variable of its type, that stands for it in the bodies.
3. **Bodies.** Each body is elaborated against its result type: a block for a `func`, a tactic block for a `theorem`. `finish` settles the terms, and `bodyOnly` checks that no variable is used only in the body.
4. **Adding.** A non-recursive member is added with `AddDefinition` or `AddTheorem`. A recursive group is first split by the calls its bodies really make, then compiled (§10).
5. **Equations.** Recursive functions get their equation theorems (§10.4).

Types, instances, axioms, aliases, and variables have their own, shorter paths (`inductive.go`, `instance.go`, `decl.go`, `vars.go`).

**Before the kernel.** `finish` elaborates what is still pending, solves instance problems, settles postponed constraints, and reports any metavariable left as "cannot infer …", naming its origin. `closed` then checks that no free variable is left. If the kernel still rejects the declaration, that is a bug of the elaborator, reported as an "internal error".

**Errors.** An error is reported to `diags`, then `panic(bailout{})` abandons the current piece of work. Two levels recover from it:

- **`check` and `typ`** recover with an *error term*, a fresh metavariable of the expected type, so that independent errors later in the declaration are reported too. The declaration is marked as failed.
- **`protect`** recovers per declaration. A failed declaration is not added, and the declarations that use it are skipped silently.

**Interruption** (`interrupt.go`). `Config.Interrupt`, the function that `goproof check` also gives the kernel (doc/Kernel.md §4.6), is called by `poll` in the long loops (postponed constraints, `simp`'s rewriting, `auto`'s search) and before any error is reported, since the error may follow from the interruption. A kernel error caused by it, from a query or an `Add`, is recognized too. Then `panic(interrupted{…})` passes through the recovery of declarations up to `Check`, which reports one error at the innermost tactic, directive, or declaration running (`active`, set by `at`), and checks no more of the package.

## 6. Terms

`check(x, expected)` elaborates the expression `x` against a type, and `elab(x, expected)` elaborates it with the expected type as a hint, returning the term and its type. `typ(x)` elaborates a type, and returns its universe level. Expected types flow down, so that unqualified constructors, anonymous constructors, numerals, and function literals know what to build. A composite literal whose type is a `List` lists elements, and becomes a chain of `Cons` ending in `Nil` (`listLit` in `ops.go`); against a list, a pattern `{p1, …, pn}` becomes the same chain of constructor patterns (`listPat` in `switch.go`).

**Applications** (`app.go`). A name, selector, bracket list, or call is taken apart into a head and argument groups (`spine`). The head is resolved: a local, an object, a method with its receiver, a constructor of the expected type. Then the arguments are matched against the head's type, parameter by parameter:

- an **implicit** parameter not given in brackets becomes a fresh metavariable;
- an **instance-implicit** one becomes a metavariable with an instance problem (§9);
- a **level** parameter becomes a level metavariable;
- an **explicit** one takes the next argument, elaborated against the parameter's type.

A head that is a type, applied to one argument, is a *conversion*: the argument is elaborated at that type, with a coercion if needed. A first attempt uses the expected type to guide the arguments; if that leads to an error, the application is elaborated again without it (`retries`), since a first-order guess like `isEven(?k) =?= isEven(n + 2)` can be wrong.

**Operators, literals, `if`** (`ops.go`, `if.go`). On `Nat`, operators become the kernel's functions. Otherwise they are class members, with instances to be resolved. Numerals become `OfNat.ofNat` at their expected type. `...` as the last argument (`restArgs` in `rest.go`) applies the head to holes for the parameters left in its type as written; after the call meets its expected type, `proveHoles` assigns the holes that are proofs a hypothesis, a part of one, or a symmetric equation or inequation (`contextFacts`), which may determine the other holes, and reports any hole left. A numeral argument whose parameter type is still a metavariable is elaborated after the call's other arguments and its expected type (`app1` in `app.go`), so that `AddComm(0, x)` is at the type of `x`. `if` becomes `Ite` or `Dite` with a `Decidable` instance.

**Postponement** (`postpone.go`). Some expressions need their expected type before they can be elaborated: an anonymous constructor `{…}`, an unqualified constructor, a function literal with untyped parameters. When the expected type is still a metavariable, such an expression becomes a *pending* metavariable, and is elaborated later (`resume`), when unification has found its type, or at the end of the declaration.

## 7. Metavariables

A *metavariable* is an unknown term: an implicit argument, a hole `_`, an instance, a pending expression, or a goal of a tactic proof. It is a free variable that the elaborator owns (`meta.go`). The kernel sees it as an ordinary free variable, and never sees it in a declaration, because every assignment is instantiated first.

Each metavariable records:

- **its type and context**: the locals in scope where it was made, which its value may use;
- **its assignment**, or none;
- **its origin**: a position and a description, as "the implicit argument A of Cons", for messages;
- **whether it is a goal**: goals are assigned only by tactics, never by unification;
- **a delayed assignment**, `λ(xs). body`, made once `body` is complete (§11).

*Level metavariables* are level parameters named `?u…`, for omitted universe levels.

**Trail.** Assignments are recorded on a trail. `mark` saves the state, and `undo` goes back to it. Unification uses this to try alternatives, and tactics to restore a proof state.

**Instantiation.** `instantiate(t)` replaces assigned metavariables by their values. Terms go to the kernel only instantiated.

**Abstraction and raising.** When the elaborator closes a binder, `λ(x). body`, an unassigned metavariable in `body` whose context includes `x` could later be assigned a term that mentions `x`. Abstraction would miss it. So `prepare` *raises* it first: it is assigned `?n(x)`, a fresh metavariable applied to the locals, and `?n` has no `x` in its context.

**Refresh.** A free variable keeps the type it was made with, but that type may mention metavariables assigned since. Before asking the kernel, `refresh` replaces such variables by copies with instantiated types.

## 8. Unification

`unify(a, b)` makes two terms definitionally equal by assigning metavariables, or fails with nothing assigned (`unify.go`). It tries:

1. **Identical terms.**
2. **No metavariables.** The kernel's `IsDefEq` decides.
3. **A metavariable at the head** (`flexCase`). If one side is a *pattern*, `?m(x1, …, xn)` applied to distinct locals, it is assigned `λ(x1, …, xn). other`, after checking that the other side uses only those locals and does not contain `?m`. The later metavariable is preferred, as its context is usually larger.
4. **Offsets on `Nat`**: `?n + 1 =?= 5` gives `?n := 4`, and `n + 2 =?= m + 1` gives `n + 1 =?= m`.
5. **`whnfCore`** on both sides, then again.
6. **Structure**: the same head constant, local, or binder, compared part by part; η for functions and structures; proof irrelevance; levels.
7. **Lazy δ**: the definition of greater height is unfolded first, as in the kernel.

A problem that cannot be decided yet, such as `?m(a) =?= f(b)` outside the pattern fragment, is *postponed*. `wakeUp` retries the postponed problems while assignments make progress. At the end of the declaration, `solvePostponed` settles what is left by first-order approximation, `?m(a1, …, an) =?= g(b1, …, bk)` as `?m =?= g` and the arguments pairwise; what still fails is "cannot solve the constraint".

## 9. Instances and classes

**Classes** (`class.go`). An interface is a structure marked as a class. Each member `m` of interface `I` becomes a package-level definition `I.m`, which takes the class's parameters as implicit arguments and the instance as an instance-implicit one, and projects the field. Laws state earlier members through these definitions, so that a law reads `op(a, one) == a`, not a projection. An inductive type marked `@class`, as `Decidable`, is a class with several constructors.

**Instances** (`instance.go`). An instance is a definition whose type is a class applied to arguments, registered for resolution with its priority.

**Deriving** (`derive.go`). After an inductive group is added, each `@derive(C)` of its types writes the source of the instance, and for `DecidableEq` of a method `T.DecEq`, from the kernel's view of the type: its parameters, printed, and the arity of each constructor, with its recursive and proof fields. The source is parsed as a file of its own and elaborated as the user's declarations, in the type's file scope, with its diagnostics captured: on failure the first one becomes a note of an error at the attribute, and the method is forgotten. `Inhabited` tries the constructors in order, each first without instances of the type parameters, then with them.

**Decidable equality** (`deceq.go`). After a structure `S` is added, `S.DecidableEq` is derived, with priority 0, if its fields have decidable equality. The equation `a == b` is expanded by eta to `Mk(a.0, …) == Mk(b.0, …)`; simp's `ctorEq` proves it equivalent to the fields' equations, resolution decides those, and `DecOfIff` combines the two. A failure declares nothing and reports nothing. The prelude's own structures have instances written by hand.

**Resolution** (`resolve.go`). An instance-implicit argument is a metavariable with an *instance problem*. `synthInstances` solves the problems whose goals have no metavariables left; at the end of the declaration, all of them. The search is depth-first with backtracking, to a depth of 32:

1. the instance parameters in scope, from the innermost;
2. the declared instances, ordered by priority, specificity, and package dependency (spec §6.8);
3. the instances derived from those by embedding, after all the declared ones of their priority.

A candidate whose type unifies with the goal is applied, and its own instance parameters are resolved recursively. If a class argument does not unify, the instance parameters that the earlier arguments determined are resolved first and the argument is tried again (`unifyPending`): `PreorderTrans[A, p Preorder[A]]`'s `Preorder.LE(?p)` unfolds to `TaskLE` once `?p` is found. Solutions of closed goals are cached per declaration.

**Resolution at once.** For notation whose result type depends on the instance, the elaborator cannot wait. `resolveNow` solves at once, treating the metavariables in the goal as outputs: `Coe[S, ?T]`, `Index[C, I, ?E]`, `Trans[…, ?t]`, and `WellFoundedRelation[?A]`.

**Embedding** (`embed.go`). An embedded structure is a field named after its type. A common ancestor reached by two paths is stored once, and the second parent becomes a generated function `S.P` that rebuilds it. Promoted fields are found through the chain of ancestors.

## 10. Inductive types, pattern matching, and recursion

### 10.1 Inductive types

`elabInductives` elaborates a group of types: the headers first, then the constructors, with the group's types as locals. It infers the universe, adds the group with `AddInductive`, then derives `CasesOn`, `Below`, `BRecOn`, `NoConfusionType`, and `NoConfusion` from `T.Rec` (`derived.go`), as definitions that the kernel checks.

**Nested types** (`nested.go`, `nestedconv.go`). A nested occurrence, as `List[Tree]` in a field of `Tree`, becomes an auxiliary type `Tree.List` of the group, a copy of `List` specialized to `Tree`. The kernel sees a mutual group. Messages print the auxiliary type as the occurrence. Conversions `ToList` and `OfList` and their inverse theorems are built from the eliminators.

### 10.2 Switch

`switch` is compiled after Lean's match compiler (`switch.go`, `casetree.go`):

1. **Patterns.** Each case's patterns are elaborated as terms over pattern locals, and its body as a function of them. Pattern variables are metavariables until the scrutinee's type has determined what it can, as for the index of `Vec.Cons`.
2. **Case tree.** The rows are split on the first column where the first row has a constructor, with `T.CasesOn`. Rows that cannot match a branch are dropped; a branch that no row covers is a "missing case" error, shown as a value.
3. **Families.** For an inductive family, the index variables are generalized, and the other index equations are solved in each branch with `NoConfusion` and `Eq.Rec`.
4. **Refinement.** Locals that depend on the scrutinee are generalized, so that each branch sees them refined.

Destructuring, `x, y := e`, is a one-case switch. The tactics `cases` and destructuring split goals through the same case tree (`splitGoal`).

### 10.3 Recursion

While a recursive group's bodies are elaborated, each use of a member is a call of its local, and is recorded with its position (`recOccs`). After elaboration:

1. **Split.** The group is split again by the calls the bodies really make, as types may have resolved a method call to another declaration.
2. **Structural recursion** (`structural.go`). For each parameter in turn, the elaborator checks that every call passes a structurally smaller value. The body is compiled through `T.BRecOn`, and each call becomes a projection from the `Below` of the smaller value.
3. **Well-founded recursion** (`wellfounded.go`). With a `decreasing` clause, the parameters are packed into nested `PSigma`s, the measure's order comes from `WellFoundedRelation`, and the body is compiled through `WellFounded.Fix`. Each call becomes an application of the induction hypothesis to a proof of its obligation. The default proof tries hypotheses, computation, the lexicographic constructors, and `omega`. Large proofs become auxiliary theorems `f._decreasingN` (`abstractProof`).
4. **Recursion on proofs** (`proofrec.go`). A theorem that recurses on a proof of an inductive predicate, which has no `BRecOn`, is compiled through `T.Rec`.

Both compilations rewrite the body with a `rewriter` (`recrewrite.go`), which generalizes the `Below` or induction hypothesis at each `CasesOn`, so that each call sees the refined parameters.

### 10.4 Equations

After a recursive group is added, `equations.go` states the equations of each function, from the case tree of its body: one theorem `f.EqN` per leaf, and `f.Unfold`. Structural equations are proved by `Eq.Refl`, well-founded ones by `WellFounded.FixEq`. `unfold` and `simp` use them.

## 11. Tactics

A theorem's body, or a `proof { … }` expression, is a tactic block (`tactic.go`). The *proof state* is a list of goals. A *goal* is a metavariable that only tactics assign, with its local context as a list of named locals.

![A goal is a metavariable; intro assigns it by a delayed λ.](figures/elab_goals.svg)

- **Assigning goals.** A tactic assigns the main goal a term, which may contain new goals. `exact e` assigns `e`. `apply f` assigns `f(?a, ?b)` and adds the explicit arguments as goals. `constructor` applies a constructor.
- **New locals.** A tactic that introduces locals, as `intro`, `cases`, and destructuring, creates a new goal in the larger context, and assigns the old goal `λ(xs). ?new` by a *delayed assignment* (`delay` in `meta.go`). It is resolved once `?new` is assigned, since only then is the body complete and can be abstracted.
- **The proof.** When no goals are left, the first goal, instantiated, is the proof term.
- **Backtracking.** A snapshot of the proof state, with a mark of the metavariables, lets `try`, `for`, and the automation restore the state after a failure (`attempt` in `tactic_ctor.go`).
- **Case analysis.** `cases` is a `switch` whose cases are goals. `induction` uses `T.Rec` directly, with a goal per constructor and an induction hypothesis per recursive field.
- **Automation.** `decide` asks the kernel to evaluate a `Decidable` instance. `simp` rewrites with `==` and `<->` proofs, combined by congruence lemmas, also under binders. `omega` reflects linear facts into the prelude's `Term`s, finds a certificate in Go by the Omega test, and lets the kernel check it; `ring` reflects both sides of an equation into polynomials, which the kernel normalizes. `linarith` combines facts by Fourier–Motzkin and proves the combination with lemmas and `ring`. `auto` is a bounded search over other tactics. Each builds an ordinary proof term (spec §7.8; [Tactics.md](Tactics.md)).

## 12. Directives, printing, and diagnostics

**Directives** run after the package is checked (`directive.go`). `#check` prints a type, `#reduce` and `#eval` reduce with the kernel's `Reduce`, `#print` prints a declaration, and `#axioms` collects the axioms a declaration depends on, by walking the constants of its value.

**Printing** (`print.go`). The `Printer` prints core terms in Goproof syntax: applications as calls, `Eq` as `==`, `Nat` literals as numerals, implicit arguments hidden, and auxiliary nested types as their occurrences. When an expected and a found type print the same, `distinct` prints them again with implicit arguments, then with universe levels.

**Diagnostics.** Errors and warnings go to a `diag.List`, with notes: the expected and found types, the goals at a failing tactic, a missing case, or the origin of a metavariable. The command prints them in GCC's style (spec Appendix B).

## 13. The prelude

`LoadPrelude` (`prelude.go`) creates the environment and calls the kernel's `InitNat`. It elaborates `std/prelude` with the built-ins already declared, then calls `InitString` and `AddQuot`, declares the quotient primitives as objects, and elaborates the files that need them or the whole prelude (`lateFiles`: `funext.gp`, `algebra.gp`, `ring.gp`, `linarith.gp`) as a second package with the same path, whose scope, methods, instances, and hints it merges. Its `Package` is the universe scope of every later package. Inductive types of the prelude wait for `PUnit`, `PProd`, `Eq`, and `HEq`, which their derived constants need.

## 14. Testing

- **Golden tests.** `elab/testdata/*.gp` are checked with the prelude. Their directive output is compared with `.out` files, and their diagnostics with `// ERROR` comments. `go test ./elab -update` regenerates the outputs.
- **Shared prelude.** Tests load the prelude once, and reset the environment with `env.Truncate` for each file (`shared_test.go`).
- **Strict mode.** In tests, an internal error, a metavariable reaching the kernel, or a kernel rejection panics instead of being reported.
- **End to end.** `examples/`, the error examples in `examples/testdata/errors/`, the specification's examples, and `std/...` are checked by tests in `cmd/goproof` and `std`.
- **Fuzzing.** `FuzzCheck` elaborates random inputs, which must not crash the elaborator or reach the kernel ill-formed. Fuzz only with limits on memory and time.
