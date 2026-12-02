# Goproof Terminology

Goproof looks like Go, but it is a proof assistant, and many of its words come from logic and type theory rather than from programming. This glossary explains them briefly, for a Go programmer. Entries are in alphabetical order. *Italic* words have entries of their own. Section numbers (§) refer to [Language_Specification.md](Language_Specification.md).

## A

**Abstraction.** A function literal, `func(x Nat) { x + 1 }`, written `λx. x + 1` in logic. In Goproof, functions are values like any other.

**Acc, accessibility.** A *predicate* saying that a value has no infinite descending chain under a relation. *Well-founded recursion* is built on it.

**Anonymous constructor.** A composite literal without a type, `{h1, h2}`, built when the expected type is known (§5.9). It proves `A && B` from proofs of `A` and `B`, or `exists(x) P(x)` from a *witness* and a proof.

**apply.** A *tactic*: use a lemma whose conclusion matches the *goal*; its premises become new goals. Like calling a function backwards: you know the result you want, and must supply the arguments.

**Arrow.** `A -> B`, the type of functions from `A` to `B`. For *propositions* it reads "A implies B": a proof of `A -> B` is a function turning proofs of `A` into proofs of `B`.

**Assumption.** A *hypothesis*. The *tactic* `assumption` closes a *goal* with a hypothesis of the same type.

**Atom.** In `omega`, a subterm it does not look inside, such as `f(x)` or `x * y`, treated as an unknown number.

**auto.** A *tactic* that searches for a proof by trying other tactics, with backtracking, to a small depth (§7.8).

**Auto-bound implicit.** A Lean feature Goproof does not have: an undeclared name in a signature becoming an *implicit parameter*. In Goproof every name is declared; see *variable*.

**Axiom.** A statement accepted without proof. The *kernel* trusts it. Goproof's standard axioms are `Propext`, `Choice`, and `Quot.Sound` (§8.7); `#axioms` lists those a theorem uses.

## B

**β-reduction.** Applying a function literal to an argument by substitution: `(func(x) { x + 1 })(2)` becomes `2 + 1`.

**Binder.** A construct that introduces a name: a function parameter, a `forall`, an `exists`, a `let`.

**Bound variable.** A variable introduced by a *binder*, as `x` in `func(x Nat) { x }`. The opposite of a *free variable*.

**BRecOn.** A *derived constant* for *structural recursion*: recursion where each call may use the results for all smaller values (§8.4).

## C

**calc.** A *tactic* for chains of equalities and inequalities, `a == b`, `_ <= c`, `_ < d`, each step with its own proof (§7.6).

**Case analysis.** Splitting a proof by the *constructors* of a value: a proof about a `Nat` splits into the case `0` and the case `n + 1`. The *tactic* `cases`, or a `switch`.

**Case tree.** What a `switch` compiles to: nested splits on one value at a time (§5.11).

**CasesOn.** A *derived constant*: case analysis without recursion. `switch` compiles to it.

**Certificate.** Data that makes a proof easy to check. `omega` finds a certificate by search, and the *kernel* checks it by *computation*.

**Class.** See *type class*.

**Classical logic.** Logic with the *excluded middle*: every proposition is true or false. Goproof is *constructive* by default; `std/classical` adds classical reasoning through the *axiom* of *choice*.

**Closed term.** A term with no *free variables*. The kernel accepts only closed declarations.

**Coercion.** An automatic conversion, inserted where a value of one type is used at another, as a `Nat` where an `Int` is expected. It comes from an *instance* of the class `Coe` (§5.6). Go has none; Goproof has only those declared.

**Computation.** Evaluation by *reduction* in the *kernel*. A proof by `rfl` or `decide` works because both sides compute to the same value.

**Congruence.** If `a == b`, then `f(a) == f(b)`. `simp` builds its proofs from congruence lemmas.

**Connective.** A logical operator: `&&` (and), `||` (or), `!` (not), `->` (implies), `<->` (if and only if).

**Constructive.** Proving existence by building the thing. In constructive logic, a proof of `A || B` says which one holds. Proofs without the *choice* axiom are constructive.

**Constructor.** One of the ways to build a value of an *inductive type*: `Zero` and `Succ` for `Nat`, `Nil` and `Cons` for `List`. Like the variants of a tagged union.

**Context.** The local names available in a *goal*: parameters and *hypotheses*, with their types.

**Core language.** The small language the *kernel* checks (§8.1). The *elaborator* translates Goproof into it.

**Currying.** Treating a function of two arguments as a function returning a function: `f(a, b)` is `f(a)(b)`. It allows *partial application*.

**Curry–Howard correspondence.** The idea behind Goproof: *propositions* are types, and proofs are values of those types. Proving `A -> B` is writing a function from `A` to `B`.

## D

**decide.** A *tactic* that proves a *decidable* proposition by evaluating it: `10 < 20 && 3 != 4`.

**Decidable.** A proposition with an algorithm that says whether it holds: `n < m` on `Nat` is decidable; "this program halts" is not. In Goproof, an *instance* of `Decidable[P]` (§6.13). `if` needs a decidable condition.

**decreasing.** The clause that gives a *measure* for *well-founded recursion* (§6.9): `func gcd(a, b Nat) Nat decreasing b`.

**Definitional equality.** Two terms equal by *computation* alone: `2 + 2` and `4`, or `double(n)` and `n + n`. The *kernel* checks it, and `rfl` proves it. Compare *propositional equality*.

**Delayed assignment.** Inside the elaborator, how a *goal* is filled in by a function whose body is still unknown. See Elaborator.md.

**Dependent type.** A type that depends on a value: `Vec[A](n)` is a list of exactly `n` elements, and `func(n Nat) Vec[A](n)` returns a type that depends on its argument. Go has nothing like it.

**Derived constant.** A definition the checker generates for every *inductive type*: `CasesOn`, `Below`, `BRecOn`, `NoConfusion` (§8.4).

**Destructuring.** Taking a value apart into its fields: `x, hx := h`, where `h` proves `exists(x) P(x)`.

**Directive.** A command to the checker, not a declaration: `#check`, `#eval`, `#reduce`, `#print`, `#axioms` (§6.11).

**δ-reduction.** Unfolding a definition: replacing `double(n)` by `n + n`.

## E

**Elaborator.** The part of the checker that turns Goproof source into *core* terms: it infers *implicit arguments*, resolves *instances*, compiles `switch` and recursion, and runs *tactics*. It is not trusted; the *kernel* checks its output. See Elaborator.md.

**Eliminator.** The function that consumes values of an *inductive type*, generated by the kernel as `T.Rec`. It is both case analysis and *induction*. All pattern matching and recursion compile to it.

**Embedding.** As in Go, a struct field given only by its type, whose fields are *promoted*. In Goproof, also how one *type class* extends another (§6.7.3).

**Environment.** The declarations checked so far, held by the *kernel*.

**Equation theorem.** A theorem stating how a recursive function computes, generated for it: `add.Eq1`, `add.Unfold` (§8.6). `unfold` and `simp` use them.

**η (eta).** The rule that a function equals `func(x) { f(x) }`, and a structure equals the structure built from its fields.

**exact.** A *tactic*: close the *goal* with this term.

**Excluded middle.** The principle `p || !p` for every proposition `p`. It is a theorem of `std/classical`, `Em`, proved from the axiom of *choice*.

**exists, existential.** `exists(x A) P(x)`: some `x` has property `P`. A proof is a *witness* and a proof that it has the property.

**Explicit argument.** An argument written in parentheses, as in Go. Compare *implicit argument*.

## F

**False.** The proposition with no proof. A proof of `False` proves anything (*ex falso*); `exfalso` changes a goal to `False`.

**Field.** As in Go. In Goproof a field may hold a proof, as `h n > 0` in a struct.

**Free variable.** A variable not bound in the term at hand, as `x` in `x + 1`.

**Function extensionality, funext.** Two functions that agree on every argument are equal. A theorem in `std/logic`, from `Quot.Sound`.

## G

**generalizing.** In `induction n generalizing m`, making the *induction hypothesis* hold for every `m`, not only the one in the goal (§7.5). Needed when `m` changes in the recursive step.

**Goal.** What is still to be proved in a *tactic* proof: a *context* of hypotheses, and a *target* after `|-`. Tactics turn goals into simpler goals until none is left.

## H

**Header context.** A position where `{` starts a block, not a composite literal: a result type, an `if` condition (§5.12). The same rule as Go's `if` and `switch`.

**Heterogeneous equality, HEq.** Equality of values whose types may differ, used inside pattern matching on *dependent types*.

**Hole.** `_` in a term: "infer this for me". See *metavariable*.

**Hypothesis.** A named proof in the *context* of a goal: a parameter like `h a <= b`, or the result of `h := lemma(x)`.

## I

**Iff.** "If and only if", `A <-> B`: each implies the other. Its proof is a pair of functions, `mp` and `mpr`.

**Implicit argument.** An argument written in brackets `[...]` and usually inferred, like the type arguments of Go generics: in `List.Length[Nat](xs)`, `Nat` is implicit and could be left out (§5.3).

**Impredicative.** A property of `Prop`: a proposition may quantify over all propositions, or over anything, and still be a proposition. `forall(p Prop) p -> p` is in `Prop`.

**Index.** A parameter of an *inductive family* that may differ between *constructors*: the length `n` of `Vec[A](n)`. Compare *parameter*.

**Induction.** Proving a statement for all values of an *inductive type* by proving it for each *constructor*, assuming it for the smaller values. For `Nat`: prove it for `0`, and for `k + 1` assuming it for `k`. The *tactic* `induction`.

**Induction hypothesis.** In a proof by induction, the assumption that the statement holds for the smaller value: `ih` in `case Succ(k, ih):`.

**Inductive family.** An *inductive type* with *indices*: `Vec[A](n)`, or `Even(n)`, whose values exist only for some `n`.

**Inductive predicate.** An inductive type in `Prop`, defining a property by rules: `Even(0)`, and `Even(n + 2)` from `Even(n)`.

**Inductive type.** A type defined by its *constructors*, possibly recursively: `type Nat inductive { Zero; Succ(n Nat) }` (§6.7.2). Like a tagged union whose variants may contain the type itself.

**Instance.** A declared implementation of a *type class* for a type: `instance NatMul Monoid[Nat] { … }` (§6.8). Unlike Go, a type never satisfies an interface implicitly.

**Instance-implicit argument.** A bracket argument found by *instance resolution*, not by unification: `[M Monoid]` (§5.3).

**Instance resolution.** The search for an *instance* of a type class, by the elaborator, when an operator or a constrained function is used (§6.8).

**intro.** A *tactic*: move the premises of the *target* into the *context*. For `A -> B`, assume `A` and prove `B`.

**ι-reduction (iota).** Computation of an *eliminator* applied to a *constructor*: how a `switch` on a known value takes its case.

## K

**Kernel.** The small, trusted part of the checker that checks every declaration. If the kernel accepts a proof, it is correct, whatever the rest of the checker did. See Kernel.md.

**K-like reduction.** A kernel rule that lets equality proofs compute even when they are not literally `Eq.Refl`.

## L

**Lemma.** A *theorem*, usually a small one used to prove others.

**Let.** A local definition, `x := e`: a name whose value stays visible to the type checker.

**Level.** A number that indexes *universes*: `Type` is at level 1, `Type(1)` at level 2. A *level parameter*, `[u Level]`, makes a declaration work at every level (*universe polymorphism*) (§5.2).

## M

**Major premise.** In an *eliminator*, the value being taken apart.

**Measure.** A value that decreases at each recursive call, proving that the recursion ends, as `b` in `gcd(a, b)` (§6.9).

**Metavariable.** An unknown term the elaborator must find: an *implicit argument*, a *hole*, a *goal*. Printed as `?A`. "Cannot infer …" means one was left unknown.

**Minor premise.** In an *eliminator*, the function that handles one *constructor*.

**Motive.** In an *eliminator*, the statement being proved for each value, or the type being computed.

**Mutual inductive types.** Types defined together, each referring to the other, like a tree and a forest of trees.

## N

**Namespace.** The names that belong to a type or function: `Nat.Succ`, `List.Length`, `add.Eq1`.

**Natural number.** A number `0, 1, 2, …`: Goproof's `Nat`, with no upper bound. `n - m` is `0` when `m > n`.

**Nested inductive type.** A type that occurs inside another type in its own constructors, as `Node(children List[Tree])` (§6.7.2).

**NoConfusion.** A *derived constant* proving that *constructors* are distinct and injective: `Zero != Succ(n)`, and `Succ(a) == Succ(b)` gives `a == b`.

**Normal form.** A term that cannot be reduced further. `#reduce` prints it.

## O

**omega.** A *tactic* that proves linear arithmetic over `Nat` and `Int`, such as `x < y -> x + 1 <= y` (§7.8).

**Opaque.** Not unfolded. Theorems are opaque: only their statements matter.

## P

**Parameter.** As in Go; and, of an *inductive type*, a bracket argument fixed for the whole type, as `A` in `List[A]`. Compare *index*.

**Partial application.** Applying a function to some of its arguments: `add(1)` is a function `Nat -> Nat`.

**Pattern.** The left side of a `switch` case, `Succ(k)` or `Cons(x, _)`, which matches values and names their parts.

**Positivity.** A rule on *inductive types*: the type may not occur to the left of an arrow in its own constructors, as in `Bad(f func(Bad) Nat)`. Without it, the logic would be inconsistent.

**Predicate.** A function returning a proposition: `func Even(n Nat) Prop`, or an *inductive predicate*.

**Prelude.** The package `std/prelude`, whose names every package sees without importing: `Nat`, `List`, `Eq`, `&&`, and the classes of operators (§6.13). Like Go's predeclared identifiers.

**Projection.** Selecting a field of a structure: `p.x`, `h.left`.

**Prop.** The *universe* of *propositions*. A value of type `Prop` is a statement, and a value of that statement is its proof.

**Proof.** A term whose type is a proposition. Written as a *tactic* block, `{ intro h; exact h }`, or directly as a term.

**Proof irrelevance.** Any two proofs of the same proposition are equal. Only *that* something is proved matters, not how.

**Proof state.** The list of *goals* during a tactic proof (§7.1).

**Proof term.** The value a tactic proof builds, which the kernel checks.

**Propositional equality.** Equality as a proposition, `a == b`, which may need a proof. `n + 0 == n` holds by computation; `0 + n == n` needs *induction*. Compare *definitional equality*.

**Propositional extensionality, Propext.** The axiom that equivalent propositions are equal: from `a <-> b`, `a == b`. `rewrite` with `<->` uses it.

**Proposition.** A statement that may be true or false: `2 + 2 == 4`, `forall(n Nat) n + 0 == n`. In Goproof, a type in `Prop`.

## Q

**Quantifier.** `forall` ("for every") and `exists` ("for some") (§5.4).

**Quotient, Quot.** The type of values of `A` up to a relation, where related values are equal. Built into the kernel; `Quot.Sound` is its axiom.

## R

**Recursor.** Another name for an *eliminator*, `T.Rec`.

**Reduction.** One step of *computation*: β, δ, ζ, ι, and η. Repeated, it reaches a *normal form*.

**Reflection.** Proving by computation: a decision procedure written in Goproof is proved correct once, and then a goal is proved by running it on a description of the goal. `decide` and `omega` work this way.

**Refinement.** In a `switch` on a variable, the variable is replaced by each case's pattern in the types, so each case knows which value it has (§5.11).

**rewrite.** A *tactic* that uses an equation `a == b` to replace `a` with `b` in the goal or a hypothesis.

**rfl.** "Reflexivity": a *tactic*, and a fact, that `a == a`. It closes `a == b` when `a` and `b` are *definitionally equal*.

## S

**simp.** A *tactic* that simplifies the goal with a set of rewrite rules, the `@simp` theorems, until nothing changes (§7.8).

**Soundness.** The property that only true statements can be proved. In Goproof, it rests on the *kernel* and the *axioms*.

**Sort.** The general name of *universes*: `Sort(0)` is `Prop`, `Sort(1)` is `Type`.

**sorry.** A placeholder for a missing proof. The checker accepts it with a warning, and the theorem is not proved.

**Statement.** The proposition a theorem proves: its result type.

**Strict positivity.** See *positivity*.

**Structural recursion.** Recursion where each call is on a part of the argument, as `add(m, k)` inside the case `Succ(k)`. Such recursion always ends, so it needs no proof (§6.9).

**Structure.** A `struct`: an inductive type with one *constructor*, written as in Go.

**Subterm.** A part of a term: `x` and `y` are subterms of `x + y`.

## T

**Tactic.** A command in a proof that transforms the *goals*: `intro`, `apply`, `induction`, `simp`. A tactic proof is a script that builds a *proof term* (§7).

**Target.** The proposition a *goal* must prove, shown after `|-`.

**Term.** Any expression of the language: values, types, propositions, and proofs are all terms.

**Termination.** Every function must end on every input, or the logic would be inconsistent: `func f(n Nat) Nat { f(n) }` would prove anything. Goproof checks it by *structural* or *well-founded recursion*.

**Theorem.** A declaration of a proposition with its proof: `theorem AddZero(n Nat) n + 0 == n { rfl }`. Its parameters are what the statement holds for.

**True.** The proposition with a trivial proof, `True.Intro`.

**Trusted base.** What one must trust for a proof to be correct: the *kernel*, the *axioms* used, and that the *statement* says what one means (§8.8).

**Type class.** An `interface` whose implementations are found automatically by *instance resolution*. Its members may include laws, propositions that every instance must prove (§6.7.4).

**Type theory.** The logic of Goproof: everything has a type, propositions are types, and proofs are values. Goproof uses a variant of the Calculus of Inductive Constructions, as Lean 4 does.

**Type.** The *universe* of ordinary types: `Nat`, `List[Nat]`, `Nat -> Bool` have type `Type`.

## U

**Unification.** Finding values for unknowns (*metavariables*) that make two terms equal; how *implicit arguments* are inferred.

**unfold.** A *tactic* that replaces a defined name by its definition (*δ-reduction*).

**Universe.** A type whose values are types. `Type` contains `Nat`; `Type(1)` contains `Type`; and so on, since `Type : Type` would make the logic inconsistent. `Prop` is the universe of propositions (§5.2).

**Universe polymorphism.** A declaration that works in every universe, through a *level parameter*: `func id[u Level, A Sort(u)](x A) A`.

## V

**Variable (`var`).** At package level, a parameter shared by the declarations that follow, so that related theorems need not repeat it: `var [A Type]` (§6.4). Not a mutable variable: Goproof has none.

## W

**Well-founded recursion.** Recursion justified by a *measure* that decreases at each call, as `gcd(b, a % b)` with `a % b < b`. Declared with `decreasing` (§6.9).

**Well-founded relation.** An order with no infinite descending chain, as `<` on `Nat`. *Well-founded recursion* uses one.

**whnf.** "Weak head normal form": a term reduced until its outermost part is a constructor, a function, or stuck. The checker's main step of computation.

**Witness.** The value that proves an existential: in `exists 2` for `exists(n Nat) n + n == 4`, the witness is `2`.

## Z

**ζ-reduction (zeta).** Replacing a `let`-bound name by its value.
