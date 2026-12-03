# The Goproof Kernel

This document describes the kernel of Goproof: the package `kernel/`. It says what the kernel is for, how it checks declarations, what goes in and comes out, how the rest of the checker uses it, and how the cache stores checked packages. The language itself is defined in [Language_Specification.md](Language_Specification.md), cited here as "spec".

## 1. Purpose

The kernel is the only trusted part of Goproof. It type-checks terms of a small core language, and adds a declaration to the environment only after checking it. Everything else, the parser, the elaborator, instance resolution, recursion compilation, tactics, and the cache, produces core terms that the kernel checks again.

So a bug outside the kernel can make a correct proof fail, but it cannot make a false statement provable. The trusted base of a proof is the kernel, the axioms the proof uses, and the statements of the theorems relied on, as a person reads them (spec §8.8).

Two rules keep this so:

- **No way around the checks.** The environment changes only through the `Add` methods, and each checks its declaration first.
- **A small kernel.** It has no unifier, no instance resolution, no termination checker, and no tactics. Terms arrive fully explicit, and recursion arrives compiled to eliminators (spec §8.5, §8.6).

The kernel is about 3,500 lines of Go, with only the standard library. It follows the design of the Lean 4 kernel.

| File | Contents |
|:---|:---|
| `name.go`, `level.go`, `expr.go` | names, universe levels, and terms |
| `env.go`, `record.go` | the environment, the `Add` methods, records |
| `check.go`, `reduce.go`, `defeq.go` | type inference, reduction, definitional equality |
| `inductive.go`, `rec.go`, `struct.go` | inductive groups, eliminators, structures |
| `nat.go`, `str.go`, `quot.go` | the built-in natural numbers, strings, and quotients |
| `api.go`, `print.go` | read-only access for the elaborator, and printing |

## 2. Terms

The core language — terms, commands, declarations, queries, and records — is summarized in ASDL in [core.asdl](core.asdl).

### 2.1 Names and levels

A `Name` is a package path and a list of parts, such as `"std/prelude".Nat.Succ` (spec §8.9). Names are compared by value.

A `Level` is a universe level: `0`, `succ(ℓ)`, `max(ℓ, ℓ)`, `imax(ℓ, ℓ)`, or a parameter `u`. Levels are compared up to the laws of `max` and `imax` (`LevelEquiv`), after normalizing.

### 2.2 Expressions

An `Expr` is a core term. There are eleven kinds:

| Kind | Term | Fields |
|:---|:---|:---|
| `KBVar` | bound variable | de Bruijn index |
| `KFVar` | free variable | id, name, type, and value if let-bound |
| `KSort` | `Sort(ℓ)` | level |
| `KConst` | constant `c[ℓ…]` | name, level arguments |
| `KApp` | application `f a` | function, argument |
| `KLam` | `λ(x : A). b` | binder name and info, domain, body |
| `KPi` | `Π(x : A). B` | binder name and info, domain, body |
| `KLet` | `let x : A := v; b` | name, type, value, body |
| `KNatLit` | natural number literal | `big.Int` value |
| `KStrLit` | string literal | Go string |
| `KProj` | projection `e.i` | structure name, field index, value |

- **Locally nameless.** Bound variables are de Bruijn indices. To go under a binder, the kernel replaces the bound variable with a fresh free variable (`instantiate1`), and abstracts it again afterwards (`abstractFVars`). A free variable carries its own type, so no context is passed around.
- **Immutable.** Terms are never changed after construction. Each stores its hash and flags computed at construction: whether it has free variables (`hasFVar`), its loose bound variables (`looseRange`), and whether it mentions level parameters (`hasLParam`). These make the common checks constant-time.
- **Binder info**, explicit, implicit, or instance-implicit, is kept for the elaborator and for printing. The kernel ignores it.

## 3. The environment

An `Env` holds the declarations checked so far, by name. A `Decl` is one of:

| Kind | Declaration | Unfolds |
|:---|:---|:---|
| `DAxiom` | an axiom: type only | never |
| `DDef` | a definition: type and value | by δ-reduction |
| `DThm` | a theorem: statement and proof | only in ι-reduction (§4.4) |
| `DInduct` | a type of an inductive group | — |
| `DCtor` | a constructor | — |
| `DRec` | an eliminator `T.Rec` | by ι-reduction |
| `DQuot` | a quotient primitive | `Quot.Lift` by ι-reduction |

### 3.1 The way in

The environment changes only through these methods. Each takes closed core terms and returns `nil`, or an `*Error` and leaves the environment as it was:

| Method | Input | Checks |
|:---|:---|:---|
| `AddAxiom(n, lps, ty)` | name, level parameters, type | the header (below) |
| `AddDefinition(n, lps, ty, val)` | and a value | the header; `val` has type `ty` |
| `AddTheorem(n, lps, ty, val)` | and a proof | the header; `ty` is a proposition; `val` has type `ty` |
| `AddInductive(lps, nparams, types)` | a group of types with constructors | §5 |
| `InitNat()` | — | declares `Bool`, `Nat`, and the operations on `Nat` (§6) |
| `InitString()` | — | checks the prelude's `List`, `Char`, `String`, and enables string literals |
| `AddQuot()` | — | checks the prelude's `Eq`, and declares the quotients |

The *header* of a declaration is checked by `checkHeader`: the name is new and not anonymous, the level parameters are distinct, and the type is closed, with no free or loose bound variables, and is itself a type, that is, its type reduces to a `Sort`.

A definition's value may not refer to the definition itself: there is no recursion in the kernel. Each definition gets a *height*, 1 + the largest height of the definitions its value uses. Definitional equality unfolds the higher one first (§4.3).

```go
// env.go
func (env *Env) AddDefinition(n Name, lparams []string, ty, val *Expr) (err error) {
	defer catch(&err)
	c := env.checkHeader(n, lparams, ty)
	c.checkValue(ty, val)
	env.decls[n] = &Decl{kind: DDef, name: n, lparams: lparams, ty: ty, val: val, height: env.height(val)}
	env.record(Record{Kind: RecDefinition, Name: n, LevelParams: lparams, Type: ty, Value: val})
	return nil
}
```

### 3.2 Errors

Inside the kernel, a failure is `panic(*Error)`. Each public method recovers it with `catch` and returns it; any other panic is a bug and propagates. An `Error` names the declaration, says what is wrong, and may give the offending term and the expected and actual types.

## 4. Checking a declaration

![The steps of checking a declaration.](figures/kernel_check.svg)

### 4.1 The checker

A `checker` serves one declaration. It knows the environment, the declaration's name for error messages, and its level parameters. It has two modes of type inference:

- **`infer`** checks every subterm: an application's argument has the function's domain type, a binder's domain is a type, a constant's level arguments match its parameters, and so on. Declarations are checked this way.
- **`inferOnly`** trusts that the term is well-typed and only computes its type. Reduction and definitional equality use it on terms that are already checked.

### 4.2 Reduction

`whnfCore` reduces a term to weak head normal form without unfolding definitions:

- **β**: `(λx. b) a` to `b[a/x]`;
- **ζ**: `let x := v; b` to `b[v/x]`, and a let-bound free variable to its value;
- **projections** of a constructor application to the field;
- **ι**: an eliminator applied to a constructor to the matching minor premise (§5.2), and `Quot.Lift` applied to `Quot.Mk`.

`whnf` also unfolds definitions at the head (δ) and computes on natural number literals (§6). `reduceFull` reduces everywhere, under binders and in arguments; `#reduce` and `#eval` use it.

### 4.3 Definitional equality

`isDefEq(a, b)` decides whether two well-typed terms are definitionally equal. It tries, in order:

1. **Pointers and structure.** Identical terms are equal.
2. **Quick cases**, which need no reduction: two binders compared binder by binder, two sorts by their levels, two literals by value.
3. **Proof irrelevance.** If the type of `a` is a proposition, `a` and `b` are equal when their types are.
4. **`whnfCore`** on both sides, then the quick cases again.
5. **Lazy δ.** While a definition is at the head of either side, unfold the one of greater height. With equal heights and the same head, first compare the arguments, then unfold both. Literal arithmetic is computed on the way.
6. **Heads and arguments.** The same constant with equivalent levels, the same free variable, the same projection of equal values, or applications with equal functions and arguments.
7. **η**: `λx. f x` against `f`; **structure η**: `x` against `Mk(x.1, …, x.n)`.
8. **Literals** against constructors: `n + 1` against `Succ(m)`, and a string against `String.Mk` of its characters.

Results are cached in both directions.

### 4.4 Theorems

A theorem's proof is checked, then never unfolded in type checking or definitional equality: proof irrelevance makes any proof as good as another. The one exception is ι-reduction. When an eliminator of a proposition meets a proof that is not a constructor, `unfoldProof` unfolds the theorems at its head until it is one. This makes well-founded recursion compute: it eliminates `Acc`, which reduces only on `Acc.Intro`, while well-foundedness is proved by theorems (spec §8.3).

### 4.5 Bounded caches

The checker caches the results of `infer`, `whnfCore`, `whnf`, and `isDefEq`, keyed by term pointers (`cache.go`).

- **Every term passed through.** `whnfCore` and `whnf` cache each term they reduce through with the final result, not only the term they started from. A value reached by two paths is then reduced once. Structural recursion depends on this: `BRecOn` shares the results for the values below in a tuple, and two projections of it reach the same term. So `Fib(n)` reduces in time linear in `n`.
- **Generations.** Long reductions make new terms at each step, so the caches would keep every intermediate term alive. When their total size reaches `maxCache` (65,536 entries), `boundCaches` starts a new generation: the current entries become the old ones, and the old ones are dropped. A hit in the old generation is copied into the new one, so the entries in use survive. Memory stays bounded; time does not, so a long `#eval` can run long.

Results are deterministic, so a cache never changes what is accepted, only how fast.

**Well-founded recursion** unfolds accessibility proofs (§4.4). The elaborator wraps the proof of well-foundedness in the prelude's `WfGen(64, …)`, which puts 2^64 layers of `Acc.Intro` before it, made as needed. Each call then unfolds a few of them, at a cost of about 64 steps, instead of the measure's own proof, whose cost may grow with the values: `AccLt(n)` takes `n` steps.

### 4.6 Interruption

Reduction is unbounded, and its caches bound memory only for their own entries: the terms of a long `#eval` can still grow without limit. So the checker can be interrupted.

```go
// env.go
func (env *Env) SetInterrupt(f func() error)
```

The checker counts the iterations of `whnfCore` and `whnf`, the comparisons of `isDefEq` that miss its cache, and the terms that `reduceFull` visits, which grow its result even when `whnf` hits its cache. Every 4096 of them, it calls `f`, if set; when `f` returns an error, the checker panics with an `*Error` carrying its message, and the `Add` method or query fails as for any other error. Each `Add` call, each replay, and each `TypeChecker` query uses the function in effect at the time. `goproof check` sets one that compares the heap with its memory limit (spec §6.1); the elaborator calls the same function in its own long loops.

**Why it does not weaken trust.** An interruption can only make a check fail, never succeed: the kernel accepts a declaration only when its check runs to the end. The function is not part of any declaration or record, so what is accepted does not depend on it, only whether a check finishes.

## 5. Inductive types

### 5.1 Checking a group

`AddInductive(lps, nparams, types)` takes a group of types, each with its type `Π(params). Π(indices). Sort(ℓ)` and its constructors. The `indChecker` checks, in order:

1. **Names.** All names, of the types, constructors, and eliminators `T.Rec`, are new and distinct.
2. **Types.** Each type is closed, ends in a sort, and has the same parameters as the first. All types of the group are in the same universe.
3. **Constructors.** Each constructor's type starts with the type's parameters, unchanged, and ends in a type of the group applied to the parameters and some indices.
4. **Positivity.** In each field, the group's types occur only strictly positively: not at all, or as the result of the field's type, `Π(y : B…). T(params, idx…)`, where the `B`s and indices do not mention them. A nested occurrence, as `List[T]`, is rejected: the elaborator translates nested types into mutual ones first.
5. **Universes.** For a type not in `Prop`, each field's universe is at most the type's.

Then it generates the eliminators. If any step fails, the declarations added so far are removed.

### 5.2 Eliminators

For each type `T` of the group, the kernel generates `T.Rec`. Its arguments are, in order: the parameters, a *motive* for each type of the group, a *minor premise* for each constructor, the indices, and the *major premise*, the value eliminated. A `recInfo` records these counts and one *rule* per constructor: the term that `T.Rec` applied to that constructor reduces to.

- **Elimination from `Prop`.** A type in `Prop` eliminates only into `Prop`, unless it is a single type with at most one constructor whose fields are all proofs or occur in the result's indices (`elimOnlyAtZero`). So `Eq`, `And`, and `False` eliminate into any universe, and `Or` and `Exists` do not.
- **K-like reduction.** For a type in `Prop` with one constructor without fields, as `Eq`, the eliminator reduces on any proof whose type matches the constructor's (`toCtorWhenK`). The type decides; the proof is not reduced.
- **Structure eliminators** reduce on any value of a structure type, through its projections (`toCtorWhenStruct`).

The elaborator derives `CasesOn`, `Below`, `BRecOn`, `NoConfusionType`, and `NoConfusion` from `T.Rec`, as ordinary definitions the kernel checks (spec §8.4).

### 5.3 Structures and projections

A structure is an inductive type with one constructor, no indices, and no recursive fields. `KProj` is its primitive projection: `e.i` has the type of field `i`, with the earlier fields replaced by their projections. A projection of a constructor application reduces to the field.

## 6. Built-in types

**Natural numbers.** `InitNat` declares `Bool` and `Nat` as inductive types, and the operations `Pred`, `Add`, `Sub`, `Mul`, `Div`, `Mod`, `Pow`, `Beq`, and `Ble` as definitions by `Nat.Rec`, checked like any others. Then it enables the literals:

- a literal `n` is definitionally equal to `Succ(…Succ(Zero))`, and an eliminator sees it as one;
- the operations on two literals are computed with `big.Int`, by `reduceNat`, instead of unfolding. Each computation agrees with the definition. `Pow` is computed only for exponents up to 2²⁴; a larger power stays unreduced.

**Strings.** `InitString` checks that the prelude declared `List`, `Char`, `Char.OfNat`, `String`, and `String.Mk` with exactly the expected types. Then a string literal is definitionally equal to `String.Mk` of the list of its characters, one per code point.

**Quotients.** `AddQuot` checks that the prelude's `Eq` and `Eq.Refl` have the expected types, then declares `Quot`, `Quot.Mk`, `Quot.Lift`, `Quot.Ind`, and the axiom `Quot.Sound`. `Quot.Lift(f, h)` applied to `Quot.Mk(r, a)` reduces to `f(a)`.

These names are fixed in the kernel, in the package `std/prelude`. The prelude declares the rest around them.

Each built-in leaves one record of its own (§8): `InitNat` must come first, and its record stands for all it declares; `InitString` and `AddQuot` come where their checks pass. Each is accepted once.

## 7. Talking to the elaborator

![The kernel, the elaborator, and the cache.](figures/kernel_api.svg)

The kernel knows nothing of source code, positions, or diagnostics. The elaborator talks to it in three ways.

**Adding declarations.** When a declaration is elaborated, the elaborator settles its terms (`finish`), checks that no metavariable or other free variable is left (`closed`), and calls an `Add` method. If the kernel rejects it, that is a bug in the elaborator, which should have caught the error first. It becomes an "internal error" diagnostic at the declaration (`add` in `elab/decl.go`). Derived constants, equation theorems, and the auxiliary theorems of recursion are added the same way.

**Reading declarations.** `Lookup(n)` returns a `Decl`, with its kind, type, value, level parameters, and height. `Inductive()`, `Ctor()`, and `Rec()` describe inductive types, constructors, and eliminators: the numbers of parameters, indices, fields, motives, and minor premises. Nothing read can change the environment.

**Asking about open terms.** A `TypeChecker` answers questions about terms that may contain free variables. Their types are trusted: they come from the elaborator.

```go
// api.go
func (env *Env) NewTypeChecker(lparams []string) *TypeChecker
func (tc *TypeChecker) Infer(e *Expr) (*Expr, error)     // check and return the type
func (tc *TypeChecker) InferOnly(e *Expr) (*Expr, error) // the type of a well-typed term
func (tc *TypeChecker) WHNF(e *Expr) (*Expr, error)
func (tc *TypeChecker) WHNFCore(e *Expr) (*Expr, error)
func (tc *TypeChecker) Unfold(e *Expr) (*Expr, error)    // one δ or literal step
func (tc *TypeChecker) IsDefEq(a, b *Expr) (bool, error)
func (tc *TypeChecker) Reduce(e *Expr) (*Expr, error)    // normal form, for #reduce and #eval
func (tc *TypeChecker) ReduceBounded(e *Expr, maxSteps uint64) (*Expr, bool, error) // within maxSteps steps
```

The elaborator's metavariables are free variables that it owns. The kernel sees them as ordinary free variables, so the elaborator unifies them itself, and asks the kernel only about terms without unassigned metavariables. A free variable keeps the type it was created with, so before asking, the elaborator replaces variables whose types have assignments by copies with instantiated types (`refresh` in `elab/meta.go`).

**Start-up.** `LoadPrelude` creates the environment, calls `InitNat`, elaborates `std/prelude`, then calls `InitString` and `AddQuot`, and elaborates the prelude's `funext.gp`, which needs `Quot.Sound`. Every package is then checked in the same environment, after the packages it imports.

### 7.1 An example

Take a package with one function and one theorem:

```go
package seq

func double(n Nat) Nat { n + n }

theorem DoubleTwo() double(2) == 4 { rfl }
```

The first `goproof check` finds no cache entry and elaborates the package:

1. `double` becomes the closed term `λ(n : Nat). Nat.Add n n`; on `Nat`, `+` is the kernel's `Nat.Add` (spec §5.7). The elaborator calls `AddDefinition`, and the kernel checks the header and the value, adds the definition with height 2 (it uses `Nat.Add`, of height 1), and records it.
2. The tactic `rfl` must show `double(2)` and `4` definitionally equal. The terms have no metavariables, so the elaborator asks its `TypeChecker`: `IsDefEq`. Lazy δ unfolds `double`, β-reduces to `Nat.Add 2 2`, and `reduceNat` computes `4`.
3. The proof term is `Eq.Refl[Nat](double(2))`. The elaborator calls `AddTheorem`, and the kernel checks it again from scratch, with its own `isDefEq`: it does not trust the answer of step 2.
4. The package has no diagnostics, so `goproof check` takes its two records and stores them, with the view, in the cache.

The second run finds the entry, replays both records through the kernel, which checks them again, and restores the view. Nothing is elaborated.

![Checking the example, then replaying it from the cache.](figures/kernel_seq.svg)

## 8. Records

Every successful `Add` call appends a `Record` to the environment: the kind and the arguments of the call. Each built-in appends a record of its own kind, with no arguments: `RecInitNat`, `RecInitString`, or `RecQuot`. `InitNat` records only itself, not the declarations it makes through `AddInductive` and `AddDefinition`. So the records rebuild the whole environment, prelude included, which is what an export holds (doc/Export.md).

```go
// record.go
type Record struct {
	Kind        RecordKind // axiom, definition, theorem, inductive group, or built-in
	Name        Name       // for an inductive group, its first type
	LevelParams []string
	Type, Value *Expr
	NumParams   int       // for an inductive group
	Types       []IndType // for an inductive group
}
```

- **`Records()`** returns them in order. The records added while checking a package are exactly what the package contributes to the environment.
- **`Replay(r)`** adds a record by calling its `Add` method, or its built-in, so it is checked again from scratch. A record from outside, as from the cache or an export, is never trusted.
- **`Truncate(n)`** removes the declarations of the records from `n` on. Nothing earlier refers to them, so the environment is as it was before them. It undoes a replay that failed part of the way, and tests use it to reuse a loaded prelude. It panics below a built-in record, which cannot be undone; callers truncate only after the prelude. It keeps the records it removed, with their declarations, until the next command, before those that an earlier `Truncate` kept, if any: the environment's records followed by those kept are always a sequence that the kernel checked in that order.
- **`Readd(r)`** puts back the first record that the last `Truncate` kept, without checking it, if it equals `r`, compared with `Equal` in every field. It is sound because nothing else can have been added since: every `Add` method, `Replay`, and the built-ins drop the records kept. So the environment is as it was when the record was checked, and the same check would succeed again. **`Next()`** returns the first record kept. The language server checks a package again this way after an edit (doc/Editor.md §5): the declarations that did not change are put back, and the first one that differs is checked, with all after it.

## 9. The cache and `.gpo` files

Elaborating a package costs much more than checking its core terms. The cache, the package `cache/`, saves the records of a checked package, so that a later check replays them through the kernel instead of elaborating again. It is not trusted.

![A cache entry, and what its key hashes.](figures/gpo.svg)

**Location.** The directory is `$GOPROOFCACHE`, or `goproof` in the user's cache directory (`os.UserCacheDir`). Each package has one file, named by a hash of its import path: `<24 hex digits>.gpo`. The option `-cache=false` of `goproof check` turns the cache off.

**Key.** The key of a package is a SHA-256 hash of:

- the cache format `Version`;
- the package's import path;
- the name and contents of each of its files, in name order;
- the import path and key of each package it imports.

So a change to a file changes its package's key, and the keys of all packages that import it, directly or not.

**Entry.** An entry holds:

| Part | Contents |
|:---|:---|
| version | `Version`; entries of another version are ignored |
| key | the key above |
| records | the package's kernel records, encoded with shared tables |
| view | what the elaborator needs to use the package: its names, methods, nested types, instances, and `@simp` theorems |
| output | the output of the package's directives, printed again on a hit |

**Encoding.** The entry is encoded with `encoding/gob`. Records are encoded with tables of names, levels, and terms: each distinct one is stored once, and refers to its parts by their index, which is always smaller than its own. Terms are shared heavily, so this keeps entries small, and decoding is a single pass. A decoder that meets a bad index or kind reports an error; it does not panic.

**Store.** `goproof check` stores a package only if it checked with no diagnostic at all, not even a warning. The entry is written to a temporary file and renamed into place, so readers never see half a file. A failure to store only loses the cache.

**Load.** For each package, in import order, the checker computes its key and looks up its file:

1. Decode the entry. It must have the current version, the same key, and the same import path.
2. Replay its records through the kernel, which checks each again.
3. Rebuild the elaborator's view (`elab.Restore`) against the packages it imports.
4. Print the stored directive output.

If any step fails, the environment is truncated back to before the entry, and the package is elaborated as if there were no cache. An interruption (§4.6) is the exception: elaborating again would not help, so it is reported as an error.

**Why it is untrusted.** A corrupt or forged entry can at worst fail to decode, fail the kernel's checks, or describe the package wrongly to the elaborator. The first two make the checker fall back to elaboration. The third can only make later elaboration fail or produce terms that the kernel rejects. No entry can put an unchecked declaration into the environment.

**Not cached.** The prelude is elaborated at every start; it is small, and the built-ins must be initialized around it. A cache entry never holds a built-in record, and the encoder refuses one. Files checked outside a module, and packages with diagnostics, are not cached either.

## 10. Testing the kernel

- **Hand-built terms.** Kernel tests build terms with a small closure DSL (`kernel/dsl_test.go`) on a test prelude (`kernel/prelude_test.go`), independent of the parser and the elaborator.
- **Must reject.** Each check has tests that it rejects bad input: non-positive types, universe inconsistencies, ill-typed values, theorems that are not propositions, duplicate names, and malformed built-ins. Interrupted checks fail, add nothing, and carry the interrupt's error (`interrupt_test.go`).
- **Fuzzing.** `FuzzKernel` checks random terms. Records are fuzzed through the cache's encoding (`cache/fuzz_test.go`). Fuzz only with limits on memory and time (`CLAUDE.md`).
- **End to end.** `goproof check std/...` and the examples run every declaration of the library through the kernel, and the cache tests replay them.
