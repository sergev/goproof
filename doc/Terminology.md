# Goproof Terminology

Goproof looks like Go, but it is a proof assistant, and many of its words come from logic and type theory rather than from programming. This document explains them for a Go programmer, one article per term, in alphabetical order. Each article starts with a one-sentence definition, then explains the idea, how Goproof realizes it, and why it is there, usually with an example. Every Goproof example is checked by the test suite, as those of the spec are.

**How to read it.**

- *Italic* words have articles of their own, and **See also** lines link to related ones. Section numbers (§) refer to the [specification](Language_Specification.md). [Kernel.md](Kernel.md), [Elaborator.md](Elaborator.md), and [Tactics.md](Tactics.md) describe the implementation.
- `e : T` says that the term `e` has type `T`, as in logic texts; Goproof source writes `h T` for a parameter. `|-` separates the hypotheses of a *goal* from its *target*. `⟶` is one step of *reduction*, and `≡` is *definitional equality*. Greek letters name the reduction rules: β, δ, ζ, ι, η.
- Comments after a directive, as in `#eval double(3) // 6`, show what it prints.

**Main examples.** Some ideas are best seen together, so a few articles hold a larger example that others refer to:

| Article | Example | Also explains |
|:---|:---|:---|
| [Curry–Howard correspondence](#curryhoward-correspondence) | the table of propositions and their proofs | connectives, arrows, proofs |
| [Eliminator](#eliminator) | `Nat.Rec`, part by part | motive, minor and major premises, ι-reduction |
| [Structural recursion](#structural-recursion) | `add` on `Nat` | case trees, `BRecOn`, equation theorems, definitional and propositional equality |
| [Inductive family](#inductive-family) | `Vec[A](n)` and `Even(n)` | indices and parameters, inductive predicates, `NoConfusion` |
| [Well-founded recursion](#well-founded-recursion) | `gcd` | measures, `Acc`, termination |
| [Goal](#goal) | a tactic proof, step by step | context, target, proof state, proof term |
| [Type class](#type-class) | `Magma` and `Monoid` | instances, instance resolution, laws |
| [Reduction](#reduction) | a term computed step by step | β, δ, ζ, ι, whnf, normal form |
| [Binder](#binder) | free and bound variables | closed terms, de Bruijn indices |

## A

### Abstraction

A function literal, `func(x Nat) { x + 1 }`, written `λx. x + 1` in logic.

The word comes from the λ-calculus: the term `x + 1`, which mentions `x`, is *abstracted* over `x` to make a function. In Goproof, as in Go, functions are values; unlike in Go, they are pure, and the checker can compute with them and compare them (*definitional equality*, *η*). Applying an abstraction to an argument substitutes the argument for the parameter; that is *β-reduction*. In the core language an abstraction is `λ(x : A). e` (§8.1).

```go
func inc() Nat -> Nat { func(x Nat) { x + 1 } }

#eval inc(41) // 42
```

**See also:** [Binder](#binder), [β-reduction](#β-reduction), [Currying](#currying).

### Acc, accessibility

A *predicate* saying that a value has no infinite descending chain under a relation; the basis of *well-founded recursion*.

`Acc(r, x)` is defined inductively, with one constructor: `x` is accessible if every `y` with `r(y, x)` is accessible.

<!-- fragment -->
```go
type Acc[u Level, A Sort(u), r A -> A -> Prop] inductive(x A) Prop {
	Intro(h func(y A) r(y, x) -> Acc[A, r](y)) : Acc[A, r](x)
}
```

A value with nothing below it is accessible at once; a value is accessible when everything below it is. So a proof of `Acc(r, x)` is a tree of all descending chains from `x`, and since it is a finite term, every chain is finite. A relation is *well-founded* (`WellFounded[A, r]`) when every value is accessible. The prelude proves that `<` on `Nat` is (`NatLtWf`), with no axioms.

Recursion on a proof of `Acc` is the general form of recursion: `WellFounded.Fix` defines `f(x)` from the values `f(y)` for all `y` below `x`, by `Acc.Rec`. To compute, `Acc.Rec` must meet the constructor `Acc.Intro`, so the kernel unfolds the theorems that prove accessibility at that point, and only there (§8.3).

**See also:** [Well-founded recursion](#well-founded-recursion), [Well-founded relation](#well-founded-relation), [Opaque](#opaque).

### Anonymous constructor

A composite literal without a type name, `{h1, h2}`, whose type comes from the expected type (§5.9).

Go elides the type of a composite literal inside another one, `[]Point{{1, 2}}`. Goproof extends this to any position with a known expected type, and to every type with one constructor: structures, `And`, `Iff`, `Exists`. Extra elements nest into the last field, so `{x, hx, hy}` is `{x, {hx, hy}}`. This makes anonymous constructors the usual way to build proofs of conjunctions and existentials:

```go
theorem Both(a, b Prop, ha a, hb b) a && b { exact {ha, hb} }

theorem Some() exists(n Nat) n + n == 4 && n > 1 { exact {2, Eq.Refl, proof { decide }} }
```

The same braces, used as a *pattern*, take a value apart: `case {x, y}:` or `intro {ha, hb}`.

**See also:** [Destructuring](#destructuring), [Structure](#structure), [Witness](#witness).

### apply

A *tactic* that uses a lemma or hypothesis whose conclusion matches the *goal*; its premises become new goals.

If the target is `c` and `g` proves `b -> c`, then after `apply g` it remains to prove `b`. It is working backwards: like calling a function whose result type you know, and leaving its arguments for later. `apply` *unifies* the final result of the function's type with the target, which determines the implicit arguments; each explicit argument that unification leaves open becomes a new goal, in order (§7.4).

```go
theorem Chain(a, b, c Prop, f a -> b, g b -> c, ha a) c {
	apply g // goal: b
	apply f // goal: a
	exact ha
}
```

**See also:** [exact](#exact), [Goal](#goal), [Unification](#unification).

### Arrow

`A -> B`, the type of functions from `A` to `B`; for *propositions*, implication.

`A -> B` is `func(A) B`, a function type whose result does not depend on its argument. It associates to the right: `A -> B -> C` is `A -> (B -> C)`, a function that takes an `A` and returns a function, by *currying*. When `A` and `B` are propositions, `A -> B` reads "A implies B", and a proof of it is a function that turns any proof of `A` into a proof of `B`. *Modus ponens*, from `A -> B` and `A` conclude `B`, is function application:

```go
theorem ModusPonens(a, b Prop, f a -> b, x a) b { exact f(x) }
```

The general form, where the result type may mention the argument, is the *dependent function type*.

**See also:** [Curry–Howard correspondence](#curryhoward-correspondence), [Dependent function type](#dependent-function-type), [intro](#intro).

### Assumption

A *hypothesis*; also the *tactic* `assumption`, which closes a *goal* with a hypothesis of the same type.

`assumption` looks through the *context* for a hypothesis whose type is definitionally equal to the target, and uses it. It saves writing `exact h` when the name does not matter, and is one of the steps of `auto`.

```go
theorem Same(a, b Prop, ha a, hb b) b { assumption }
```

**See also:** [Hypothesis](#hypothesis), [Context](#context).

### Atom

In `omega` and `simp`, a subterm treated as an unknown, without looking inside.

`omega` understands `+`, `-`, multiplication and division by literals, and comparisons. Anything else, as `f(x)`, `x * y`, or `xs.Length()`, becomes an atom: a fresh unknown integer. Equal atoms are the same unknown. So `omega` proves `f(x) + 1 > f(x)` by treating `f(x)` as a number, but cannot use what `f` computes.

**See also:** [omega](#omega).

### auto

A *tactic* that searches for a proof by trying other tactics, with backtracking, to a small depth (§7.8).

`auto` tries, at each step, `assumption`, `rfl`, `contradiction`, `intro`, `decide` on closed targets, `omega`, splitting `&&` and `<->`, choosing a side of `||`, taking apart `&&` and `exists` hypotheses, and applying hypotheses and the lemmas listed after it. A step that leaves goals must close them within the depth, 5. If it finds nothing, the proof state is unchanged.

```go
theorem Trans3(a, b, c Prop, f a -> b, g b -> c) a -> c { auto }
```

![The search of auto: each node a proof state, each edge a step.](figures/auto.svg)

**See also:** [Tactic](#tactic), [simp](#simp), [omega](#omega).

### Auto-bound implicit

A Lean feature that Goproof does not have: a name used in a signature without a declaration, which becomes an *implicit argument* by itself.

In Lean, `theorem foo (xs : List α)` makes `α` an implicit parameter silently. In Goproof every name is declared: as a bracket parameter, `[A Type]`, or once for many declarations with a *variable*, `var [A Type]`. A misspelled name is then an error, not a new parameter.

**See also:** [Variable](#variable-var), [Implicit argument](#implicit-argument).

### Axiom

A statement accepted without proof; the *kernel* trusts it.

An `axiom` declares a constant with a type and no value. It is how a theory states its basic assumptions, and also the easiest way to make a logic inconsistent: `axiom Magic(p Prop) p` proves everything. So axioms are counted. `#axioms name` lists those a declaration depends on, through every declaration it uses.

```go
axiom Magic(p Prop) p

theorem Everything() 1 == 2 { exact Magic(1 == 2) }

#axioms Everything // Everything depends on axioms: Magic
```

Goproof has three standard axioms, the same as Lean's, and consistent together (§8.7):

- `Quot.Sound`, built into the kernel with *quotients*: related values have equal classes;
- `Propext` in `std/logic`, *propositional extensionality*;
- `Choice` in `std/classical`, the axiom of *choice*.

The prelude uses none of them. Reduction stops at an axiom, since it has no value: a definition that uses `Choice` does not compute. `sorry` is an axiom too, `SorryAx`.

**See also:** [Trusted base](#trusted-base), [Choice](#choice), [Propext](#propositional-extensionality-propext), [sorry](#sorry).

## B

### β-reduction

Applying a function literal to an argument by substitution: `(func(x) { x + 1 })(2)` becomes `2 + 1`.

β (beta) is the basic rule of computation in the λ-calculus: `(λx. b) a ⟶ b[a/x]`, the body `b` with `a` in place of `x`. Every function call computes by it, after *δ-reduction* has replaced a function's name by its body. The kernel substitutes carefully, so that a bound name in `b` never captures a free variable of `a`; with *de Bruijn indices* this is automatic.

```go
#reduce (func(x Nat) { x * x })(7) // 49
```

**See also:** [Reduction](#reduction), [Abstraction](#abstraction).

### Below

A *derived constant*: `T.Below(t)` is the type of the results of a recursion on all values structurally smaller than `t`.

For `Nat`, `Nat.Below(motive, n)` is, roughly, a tuple of `motive(n-1)`, `motive(n-2)`, …, `motive(0)`, built from `PProd` and ended by `PUnit`. *Structural recursion* compiles through `T.BRecOn`, which gives the function body this tuple: a recursive call on a smaller value becomes a projection out of it. Types in `Prop` that eliminate only into `Prop` have no `Below`.

**See also:** [BRecOn](#brecon), [Structural recursion](#structural-recursion).

### Binder

A construct that introduces a name for the term it encloses: a function parameter, `forall`, `exists`, a local definition, a pattern variable.

The name a binder introduces is in scope only inside the binder's body. A variable occurrence that refers to an enclosing binder is *bound*; one that does not is *free*, and refers to the context. A term with no free variables is *closed*.

![Bound and free variables, a closed term, and de Bruijn indices.](figures/term_binders.svg)

Names of bound variables do not matter: `func(x Nat) { x }` and `func(y Nat) { y }` are the same term (*α-equivalence*). So the kernel does not store the names; a bound variable is a number, its *de Bruijn index*: how many binders lie between it and its own. Names are kept beside the term only to print it.

**See also:** [Bound variable](#bound-variable), [Free variable](#free-variable), [Closed term](#closed-term), [de Bruijn index](#de-bruijn-index).

### Bound variable

A variable that refers to a *binder* of the term it occurs in, as `x` in `func(x Nat) { x + y }`.

The opposite of a *free variable*. Renaming a bound variable, with its binder, does not change the term. In the kernel, bound variables are *de Bruijn indices*; when a tactic or the elaborator goes under a binder, it replaces the bound variable by a fresh free variable, a *local*, that carries its type.

**See also:** [Binder](#binder).

### BRecOn

A *derived constant* for *structural recursion*: recursion where each call may use the results for all smaller values (§8.4).

`T.BRecOn(t, F)` computes a result for `t` by a function `F` that receives `t` and `T.Below(t)`, the results for every value structurally smaller than `t`. This is *course-of-values* recursion, stronger than the one-step recursion of the *eliminator*: `fib(n + 2)` may use both `fib(n + 1)` and `fib(n)`. The elaborator compiles each structurally recursive function into `BRecOn`, so the kernel never sees a recursive definition.

```go
#check Nat.BRecOn // Nat.BRecOn[u Level, motive Nat -> Sort(u)](t Nat, F func(t1 Nat) Nat.Below(t1) -> motive(t1)) motive(t)
```

**See also:** [Structural recursion](#structural-recursion), [Below](#below), [Eliminator](#eliminator).

## C

### calc

A *tactic* for chains of equalities and inequalities, each step with its own proof (§7.6).

A pen-and-paper proof often reads `a ≤ b < 10 ≤ 11`, with a reason for each step. `calc` writes it so: each step is a relation and its proof, and `_` stands for the previous right side. Steps combine through instances of the class `Trans`: `<=` then `<` gives `<`, and `==` combines with anything.

```go
theorem Cl(a, b Nat, h1 a <= b, h2 b < 10) a < 11 {
	calc {
		a <= b  : h1
		_ < 10  : h2
		_ <= 11 : proof { omega }
	}
}
```

**See also:** [Tactic](#tactic), [Type class](#type-class).

### Case analysis

Splitting a proof or a definition by the *constructors* of a value.

Every natural number is `0` or `n + 1`; every list is `Nil` or `Cons(x, xs)`; a proof of `A || B` is `Inl(a)` or `Inr(b)`. To prove something about a value, it suffices to prove it in each case, with the value replaced by the constructor. In definitions, case analysis is `switch`; in proofs, the *tactic* `cases`, or a `switch` in a term. Both compile to `T.CasesOn`.

```go
theorem OrSwap(a, b Prop, h a || b) b || a {
	cases h {
	case Inl(ha): right; exact ha
	case Inr(hb): left; exact hb
	}
}
```

Unlike *induction*, case analysis gives no *induction hypothesis*. For an *inductive family*, constructors that the indices rule out give no case at all.

**See also:** [CasesOn](#caseson), [Pattern](#pattern), [Refinement](#refinement), [Induction](#induction).

### Case tree

What a `switch` with several cases and nested patterns compiles to: a tree of splits on one value at a time (§5.11).

The kernel knows only `T.CasesOn`, which splits one value by its constructors. A `switch` on two lists, with patterns in two columns, becomes nested splits. The elaborator splits the first column where the first remaining row has a constructor, keeps the rows that can match each branch, and goes on until each branch has one row. A branch with no row is a missing case, an error; a row that no branch reaches can never match, also an error.

![How a switch on two lists compiles to a tree of CasesOn.](figures/casetree.svg)

The leaves of the tree also give a recursive function its *equation theorems*: one per leaf.

**See also:** [CasesOn](#caseson), [Pattern](#pattern), [Equation theorem](#equation-theorem).

### CasesOn

A *derived constant*: case analysis without recursion. `switch`, *destructuring*, and `cases` compile to it.

`T.CasesOn` is `T.Rec` with the *induction hypotheses* dropped: one function per constructor, which receives the constructor's fields. It is a definition, built from `T.Rec` by the elaborator and checked by the kernel.

```go
#check Nat.CasesOn // Nat.CasesOn[u Level, motive Nat -> Sort(u)](t Nat, Zero motive(Nat.Zero), Succ func(x Nat) motive(Nat.Succ(x))) motive(t)
```

**See also:** [Eliminator](#eliminator), [Case tree](#case-tree), [Derived constant](#derived-constant).

### Certificate

Data that makes a proof easy to check, found by a search that need not be trusted.

Finding a proof can be hard, while checking one is easy. `omega` searches, in Go, for a combination of the hypotheses that adds up to a contradiction such as `0 < 0`. The combination, a list of coefficients, is the certificate. The proof term hands it to `CheckSound`, a function of the prelude proved correct once, and the kernel runs the check by *computation*. If the search had a bug, the check would fail; it can never prove something false.

**See also:** [Reflection](#reflection), [omega](#omega).

### Choice

The axiom that turns a proof that a type is non-empty into an element of it (§8.7).

<!-- fragment -->
```go
axiom Choice[u Level, A Sort(u)](h Nonempty[A]) A // std/classical
```

A proof of `Nonempty[A]` or of `exists(x A) P(x)` says that a value exists, but, by *proof irrelevance*, a proof cannot be taken apart to get the value out. `Choice` does it anyway, by fiat. The value it gives is unknown, so a definition that uses it does not compute. From `Choice`, `Propext`, and `Quot.Sound` follows the *excluded middle* (Diaconescu's theorem), so `Choice` is what makes Goproof's logic *classical*. `std/classical` builds on it `Choose`, which picks a witness of an existential, and `Em`.

**See also:** [Axiom](#axiom), [Classical logic](#classical-logic), [Excluded middle](#excluded-middle).

### Class

See [Type class](#type-class).

### Classical logic

Logic with the *excluded middle*: every proposition is true or false.

In everyday mathematics, to prove `P` it is enough to show that `!P` is absurd. That is classical reasoning, and it needs `P || !P` for every `P`. Goproof's logic is *constructive* by default: the prelude proves `P || !P` only for *decidable* `P`. Importing `std/classical` adds the axiom of *choice*, and with it `Em(p)` for every proposition, `ByContradiction`, and `NotNot`:

```go
import "std/classical"

theorem DoubleNeg(p Prop, h !!p) p {
	cases classical.Em(p) {
	case Inl(hp): exact hp
	case Inr(hn): exfalso; exact h(hn)
	}
}

#axioms DoubleNeg // DoubleNeg depends on axioms: Quot.Sound, classical.Choice, logic.Propext
```

Classical proofs are as valid as others; they just do not compute, and `#axioms` shows that they are classical.

**See also:** [Constructive](#constructive), [Choice](#choice), [Decidable](#decidable).

### Closed term

A term with no *free variables*.

A closed term means the same in every context: `2 + 2`, `func(x Nat) { x }`. A term that mentions a local `n` is open; it makes sense only where `n` is defined. Declarations are closed: the kernel adds only closed terms to the *environment*, and the elaborator closes a declaration over its parameters before sending it. `#eval` needs a closed term, since it must compute a value.

**See also:** [Binder](#binder), [Free variable](#free-variable).

### Coercion

A conversion from one type to another, as from `Nat` to `Int`, inserted by a conversion `T(e)` (§5.6).

The coercions are those declared by instances of the class `Coe[S, T]`; the prelude declares one, from `Nat` to `Int`. A conversion `T(e)`, where `e` has type `S`, inserts `Coe.coe(e)` when `S` and `T` differ. As in Go, conversions are explicit: using a `Nat` where an `Int` is expected, without `Int(…)`, is a type mismatch. So a statement shows where each coercion applies, which matters: `Int(a - b)` subtracts natural numbers, truncating at `0`, while `Int(a) - Int(b)` subtracts integers.

```go
func neg(n Nat) Int { -Int(n) }

#eval neg(5) // Int.NegSucc(4)
```

`Int.NegSucc(4)` is `-5`: an `Int` is either `OfNat(n)`, for `n`, or `NegSucc(n)`, for `-(n + 1)`. The coercion is a function like any other, and lemmas about it (`int_cast.gp` in the prelude) let `omega` and `simp` reason across it.

**See also:** [Type class](#type-class), [Instance](#instance).

### Computation

Evaluation by *reduction* in the *kernel*.

Goproof generates no code; to evaluate is to reduce a term to a *normal form*, by the rules β, δ, ζ, ι, and η, as `#reduce` and `#eval` do. Computation matters to proofs because the kernel identifies terms that compute to the same value: `2 + 2 == 4` holds by `rfl`, since both sides reduce to `4`. Tactics such as `decide` and `omega` turn whole proofs into computations (*reflection*). Natural number literals compute with arbitrary precision; the kernel does not count in unary.

```go
#eval 2^100 // 1267650600228229401496703205376
```

**See also:** [Reduction](#reduction), [Definitional equality](#definitional-equality), [Reflection](#reflection).

### Congruence

The principle that equal arguments give equal results: if `a == b`, then `f(a) == f(b)`.

In Goproof it is the prelude's `CongrArg(f, h)`, proved by rewriting with `h`. `simp` builds its proofs from congruence: to rewrite `a` to `b` deep inside a term, it proves `a == b` and lifts the equation through each enclosing function.

```go
theorem SuccEq(a, b Nat, h a == b) a + 1 == b + 1 { exact CongrArg(Nat.Succ, h) }
```

**See also:** [simp](#simp), [rewrite](#rewrite), [Propositional equality](#propositional-equality).

### Connective

A logical operator that builds propositions from propositions: `&&` (and), `||` (or), `!` (not), `->` (implies), `<->` (if and only if).

In Goproof each is a type (§5.7): `A && B` is the structure `And[A, B]`, `A || B` the inductive type `Or[A, B]`, `!A` the function type `A -> False`, `A <-> B` the structure `Iff[A, B]`. A proof is a value of that type, built by its constructors and used through its eliminator, as the figure under *Curry–Howard correspondence* shows. `&&` and `||` always build propositions; the functions on `Bool` are `and`, `or`, and `not`.

**See also:** [Curry–Howard correspondence](#curryhoward-correspondence), [Iff](#iff), [Quantifier](#quantifier).

### Constructive

Proving existence by building the thing; logic without the *excluded middle*.

In constructive logic, a proof of `A || B` says which one holds, and a proof of `exists(n Nat) P(n)` contains a number. Such proofs compute. Goproof is constructive unless a proof uses the axiom of *choice*, directly or through `std/classical`; `#axioms` tells.

**See also:** [Classical logic](#classical-logic), [Decidable](#decidable).

### Constructor

One of the ways to build a value of an *inductive type*: `Zero` and `Succ` for `Nat`, `Nil` and `Cons` for `List`.

A constructor is like a variant of a tagged union, with its fields. Unlike Go's union types simulated with interfaces, the set of constructors is closed: every value of the type is built by one of them, and a `switch` over them is exhaustive. Constructors are also *injective* and *disjoint*: `Succ(a) == Succ(b)` only if `a == b`, and `Zero` is never `Succ(n)` (*NoConfusion*). Constructors live in the type's *namespace*, `Nat.Succ`, but may be written unqualified where the type is expected.

```go
type Color inductive {
	Red
	Green
	Blue
}

func next(c Color) Color {
	switch c {
	case Red:   Green
	case Green: Blue
	case Blue:  Red
	}
}
```

**See also:** [Inductive type](#inductive-type), [Eliminator](#eliminator), [Pattern](#pattern).

### Context

The local names available in a *goal* or a term: parameters, *hypotheses*, local definitions, each with its type.

When the checker elaborates a body, the context holds the declaration's parameters; each binder it goes under adds one. In a tactic proof, every goal has its own context, displayed above the `|-`. Tactics change it: `intro` adds to it, `revert` removes from it, `cases` replaces a variable by the fields of a constructor.

**See also:** [Goal](#goal), [Hypothesis](#hypothesis).

### Core language

The small language the *kernel* checks (§8.1).

A core term is a *universe* `Sort(ℓ)`, a constant, a variable, an application, an abstraction, a *dependent function type*, a `let`, a literal, or a projection. That is all. Everything else in the source, as implicit arguments, operators, `switch`, recursion, `if`, type classes, and tactics, is turned into these by the *elaborator*. A small core keeps the kernel small, and the kernel is what must be trusted.

**See also:** [Elaborator](#elaborator), [Kernel](#kernel).

### Currying

Treating a function of several arguments as a function of one argument that returns a function: `f(a, b)` is `f(a)(b)`.

In Goproof, `func(x A, y B) C` is the same type as `func(x A) func(y B) C`, and `A -> B -> C` is `A -> (B -> C)`. So any function can be applied to fewer arguments than it takes: *partial application*. The name honours Haskell Curry.

```go
func add3(a, b, c Nat) Nat { a + b + c }

func add10() Nat -> Nat { add3(4, 6) }

#eval add10(5) // 15
```

**See also:** [Partial application](#partial-application), [Arrow](#arrow).

### Curry–Howard correspondence

The idea behind Goproof: *propositions* are types, and proofs are values of those types.

A type is a set of possible values; a proposition is a claim that may have proofs. Curry and Howard noticed that the rules for building proofs are exactly the rules for building programs. A proof of `A -> B` is a function from proofs of `A` to proofs of `B`. A proof of `A && B` is a pair. A proof of `A || B` is a tagged union that says which side holds. A proof of `forall(x T) P(x)` is a function that, for each `x`, returns a proof of `P(x)`. `False` is a type with no values, so it has no proof.

![Propositions as types: each logical form, and what a proof of it is.](figures/term_curry_howard.svg)

So one language serves for programs and proofs, and one type checker, the *kernel*, checks both. Compare a function and a theorem with the same body:

```go
func apply[A, B Type](f A -> B, x A) B { f(x) }

theorem ModusPonens[a, b Prop](f a -> b, x a) b { exact f(x) }
```

The difference is where they live: `A` is in `Type`, `a` in `Prop`. Proofs in `Prop` are *irrelevant*: only their existence matters, not which one.

**See also:** [Proposition](#proposition), [Proof](#proof), [Prop](#prop), [Connective](#connective), [Type theory](#type-theory).

## D

### de Bruijn index

A bound variable represented by a number: how many *binders* lie between it and the one that binds it.

In `λ(y : Nat). λ(x : Nat). x + y`, the kernel stores `x` as `#0`, bound by the nearest binder, and `y` as `#1`. Two terms that differ only in the names of bound variables are then identical, and substitution cannot capture a variable by mistake. Goproof's kernel uses de Bruijn indices for bound variables and named, typed free variables, *locals*, for the context, as Lean's does (§8.1). The figure under *Binder* shows both.

**See also:** [Binder](#binder), [Bound variable](#bound-variable).

### decide

A *tactic* that proves a *decidable* proposition by evaluating it.

For a closed proposition `p` with an instance of `Decidable[p]`, `decide(p)` is a `Bool` that the kernel can compute. If it computes to `true`, the prelude's theorem `OfDecideEqTrue` turns `Eq.Refl(true)` into a proof of `p`. So the proof is one line, and all the work is done by the kernel's *computation*: this is *reflection* at its simplest.

```go
theorem Dc() 10 < 20 && 3 != 4 { decide }
```

`decide` fails if the proposition is false, or has free variables, as `n < n + 1`, since then nothing computes. Use `omega` or `simp` for those.

**See also:** [Decidable](#decidable), [Reflection](#reflection), [Computation](#computation).

### Decidable

A proposition for which an algorithm says whether it holds; in Goproof, one with an *instance* of `Decidable[P]` (§6.13).

`n < m` on `Nat` is decidable: compare the numbers. `forall(n Nat) f(n) == 0` in general is not, since no program can try every `n`. In Goproof, `Decidable[p]` is a class with two constructors, `IsTrue(h p)` and `IsFalse(h !p)`: a decision carries its proof. The prelude has instances for equality on `Nat`, `Int`, `Bool`, `Char`, `String`, lists and pairs, for comparisons, and for the connectives of decidable propositions; a structure gets one for `==` when its fields have them.

`if` needs a decidable condition, since it must choose a branch by computing. This is why a Goproof `if` reads like Go's even though `a < b` is a proposition:

<!-- errors -->
```go
func max(a, b Nat) Nat { if a <= b { b } else { a } }

func choose(p Prop) Nat { if p { 1 } else { 0 } } // ERROR "Decidable"
```

**See also:** [decide](#decide), [Classical logic](#classical-logic), [Type class](#type-class).

### decreasing

The clause that gives a *measure* for *well-founded recursion* (§6.9): `func gcd(a, b Nat) Nat decreasing b`.

When a function's recursive calls are not on structurally smaller values, the checker needs a reason to believe it terminates. `decreasing m` names a value, a `Nat`, a tuple ordered lexicographically, or a type with a `WellFoundedRelation`, that each recursive call makes smaller. Each call gives a proof obligation; the checker proves it, by default with hypotheses in scope and `omega`, or with the `proof { … }` given after the measure. See *Well-founded recursion* for an example.

**See also:** [Well-founded recursion](#well-founded-recursion), [Measure](#measure), [Termination](#termination).

### Definitional equality

Equality of terms by *computation* alone, which the kernel checks without a proof; written `≡`.

Two terms are definitionally equal if they reduce to the same thing, by the rules β, δ, ζ, ι, η, and *proof irrelevance* (§8.3): `2 + 2 ≡ 4`, `double(n) ≡ n + n` if `double` is so defined, `(func(x) { x })(a) ≡ a`. The kernel decides it, and it is everywhere: a term of type `A` may be used where `B` is expected whenever `A ≡ B`. A proof of `a == b` by `rfl` is just the statement that `a ≡ b`.

Definitional equality is weaker than truth. It follows the definitions as written. With `add` recursing on its second argument (see *Structural recursion*), `add(n, 0) ≡ n` by one ι step, but `add(0, n)` is stuck, because `n` is a variable and no case applies. So `add(0, n) == n` is true but not definitional: it is a *propositional equality*, which needs a proof by induction. The same holds for the built-in `+`:

```go
#reduce func(n Nat) { n + 0 } // func(n Nat) { n }
#reduce func(n Nat) { 0 + n } // func(n Nat) { Nat.Rec(0, func(k, ih Nat) { Nat.Succ(ih) }, n) }
```

**See also:** [Propositional equality](#propositional-equality), [Reduction](#reduction), [rfl](#rfl).

### Delayed assignment

Inside the elaborator, how a *goal* is solved by a function whose body is still unknown.

When a tactic such as `intro h` runs on a goal `?g : A -> B`, it makes a new goal `?b : B` in a context with `h : A`, and must assign `?g := λ(h : A). ?b`. But the abstraction over `h` cannot be computed while `?b` is unknown, since its value may mention `h`. So the assignment is delayed: recorded, and made once `?b` is solved (Elaborator.md §7, Tactics.md §2). The kernel never sees this; it receives the finished *proof term*.

**See also:** [Metavariable](#metavariable), [Goal](#goal), [intro](#intro).

### Dependent function type

A function type whose result type depends on the argument's value: `func(n Nat) Vec[A](n)`; also called a Π-type.

In Go, a function's result type is fixed. In Goproof the result type may name a parameter: `func(n Nat) Vec[A](n)` returns, for each `n`, a vector of length exactly `n`. `forall(n Nat) P(n)` is the same thing for propositions: a function that returns, for each `n`, a proof of `P(n)`. The *arrow* `A -> B` is the special case where `B` does not mention the argument. In the core, all of these are `Π(x : A). B` (§8.1).

```go
func NatTuple(n Nat) Type {
	switch n {
	case 0:     Nat
	case k + 1: Prod[Nat, NatTuple(k)]
	}
}

func zeros(n Nat) NatTuple(n) {
	switch n {
	case 0:     0
	case k + 1: {0, zeros(k)}
	}
}

#reduce zeros(2) // Prod.Mk(0, Prod.Mk(0, 0))
```

`NatTuple(n)` computes a type: `Nat` for `0`, pairs for more. `zeros` returns a value of that type, so its result type depends on its argument; each case of its `switch` knows which `n` it has (*refinement*), and returns the type for it.

**See also:** [Dependent type](#dependent-type), [Arrow](#arrow), [Quantifier](#quantifier).

### Dependent pair

A pair whose second component's type depends on the first: `Sigma`, `PSigma`, and, for propositions, `Exists`.

A proof of `exists(n Nat) n > 5` is a pair of a number `n` and a proof of `n > 5`: the type of the proof depends on the number. `Sigma[A, B]` is the same for data, with `B` a family of types. A structure whose field types mention earlier fields, as `Dep` in §6.7.3, is a dependent pair with names.

```go
type Pos struct {
	n Nat
	h n > 0 // depends on n
}

func one() Pos { Pos{1, proof { omega }} }
```

**See also:** [Dependent type](#dependent-type), [exists](#exists-existential), [Structure](#structure).

### Dependent type

A type that depends on a value: `Vec[A](n)`, the lists of exactly `n` elements, or `n > 0`, the proofs that `n` is positive.

Go's generic types depend on types: `List[T]`. Dependent types also depend on values, which lets a type state a property: `Vec[A](n + 1)` cannot be empty, so taking its head needs no error case. Every proposition about a value, as `n + 0 == n`, is a dependent type. Type checking then needs computation: `Vec[A](2 + 1)` and `Vec[A](3)` must be the same type, and they are because `2 + 1 ≡ 3`.

**See also:** [Inductive family](#inductive-family), [Dependent function type](#dependent-function-type), [Dependent pair](#dependent-pair).

### Derived constant

A definition the checker generates for every *inductive type*, from its *eliminator*: `CasesOn`, `Below`, `BRecOn`, `NoConfusionType`, and `NoConfusion` (§8.4).

The kernel generates only `T.Rec`. Everything the elaborator needs to compile `switch`, recursion, and constructor reasoning is defined from it, as Lean does, and checked by the kernel like any other definition. So these constants add convenience without adding trust. Their names are reserved in every type's namespace.

| Constant | What it is | Used by |
|:---|:---|:---|
| `T.CasesOn` | case analysis without recursion | `switch`, `cases`, destructuring |
| `T.Below` | the results for all smaller values | `BRecOn` |
| `T.BRecOn` | course-of-values recursion | structural recursion |
| `T.NoConfusionType`, `T.NoConfusion` | constructors are injective and disjoint | `switch` on families, `simp`, `contradiction` |

**See also:** [Eliminator](#eliminator), [CasesOn](#caseson), [BRecOn](#brecon), [NoConfusion](#noconfusion).

### Destructuring

Taking a value of a single-constructor type apart into its fields: `x, hx := h`.

As Go assigns the results of a multi-value call, `a, b := e` with one value on the right names the fields of `e`. It works on structures, `&&`, `Iff`, `exists`, and any type with one constructor, and the last name takes the rest, nested. Destructuring is a one-case `switch`, so it compiles to `CasesOn`. An existential is taken apart only when the result is a proof, since a proof of `exists` cannot give up its witness to a computation (*elimination from Prop*).

```go
theorem Split(p func(Nat) Prop, h exists(n Nat) p(n) && n > 0) exists(n Nat) p(n) {
	n, hp, hn := h
	exists n
	exact hp
}
```

**See also:** [Anonymous constructor](#anonymous-constructor), [Elimination from Prop](#elimination-from-prop), [Pattern](#pattern).

### Directive

A command to the checker, not a declaration: `#check`, `#eval`, `#reduce`, `#print`, `#axioms` (§6.11).

Directives ask questions about a package after it is checked, and print the answers:

| Directive | Prints |
|:---|:---|
| `#check e` | the type of `e`, or the signature of a declaration |
| `#reduce e` | the *normal form* of `e` |
| `#eval e` | the value of a closed term of a data type, such as `Nat`, `List`, or `String` |
| `#print name` | the declaration |
| `#axioms name` | the *axioms* it depends on |

```go
func half(n Nat) Nat {
	switch n {
	case k + 2: half(k) + 1
	default:    0
	}
}

#eval half(7)   // 3
#check half.Eq3 // half.Eq3[k Nat]() half(k + 2) == half(k) + 1
```

**See also:** [Computation](#computation), [Axiom](#axiom).

### δ-reduction

Unfolding a definition: replacing `double(n)` by `n + n`.

δ (delta) replaces a constant by its body. Functions unfold this way; theorems do not (they are *opaque*), and axioms cannot. To compare `double(n)` with `n + n`, the kernel unfolds `double`. To avoid unfolding more than needed, it unfolds lazily: when both sides are applications of definitions, first the one defined later, of greater *height*. The tactic `unfold` performs δ-reduction on chosen names in a goal.

**See also:** [Reduction](#reduction), [unfold](#unfold), [Opaque](#opaque).

## E

### Elaborator

The part of the checker that turns Goproof source into *core* terms. It is not trusted; the *kernel* checks its output.

Source code leaves out a lot: implicit arguments, instances, the motive of an eliminator, the types of local functions. Recursion is written directly, and proofs as tactic scripts. The elaborator fills all of this in. It infers implicit arguments by *unification*, finds instances by *instance resolution*, compiles `switch` into `CasesOn` and recursion into `BRecOn` or `WellFounded.Fix`, runs *tactics*, and generates *equation theorems*. It is most of the checker, and the complicated part (Elaborator.md).

![The path of a declaration through the checker. Only the kernel is trusted.](figures/trust.svg)

Because every declaration it produces is checked by the kernel, a bug in the elaborator can make a correct program fail to check, but cannot make a false theorem pass. This is the *de Bruijn criterion*: a large, convenient system whose output a small checker verifies.

**See also:** [Kernel](#kernel), [Core language](#core-language), [Metavariable](#metavariable), [Trusted base](#trusted-base).

### Elimination from Prop

The rule that a proof can be taken apart only to prove another proposition, with a few exceptions (§8.4).

By *proof irrelevance* all proofs of a proposition are equal. If one could compute data from a proof, as the number in a proof of `exists(n Nat) P(n)`, two equal proofs could give different numbers, which is a contradiction. So the eliminator of a type in `Prop` has a motive into `Prop` only. The exception is a type with at most one constructor whose fields are all proofs or indices, as `False`, `And`, `True`, and `Eq`: taking it apart reveals nothing that could differ, so it may eliminate into any universe. This is also called *subsingleton elimination*.

In practice: inside a proof, `cases h` on `h : exists(n Nat) P(n)` gives `n`. Inside a function returning a `Nat`, it is an error; use `Choice` (`classical.Choose`), or make the type data, a `PSigma`.

**See also:** [Eliminator](#eliminator), [Proof irrelevance](#proof-irrelevance), [Choice](#choice).

### Eliminator

The function that consumes values of an *inductive type*, generated by the kernel as `T.Rec`. It is both case analysis and *induction*; all pattern matching and recursion compile to it.

An inductive type is defined by how its values are built. Its eliminator says how they are used: to define a result for every value, give a result for each constructor, assuming results for the recursive fields. For `Nat`:

![The parts of an eliminator, Nat.Rec, and its ι-reduction.](figures/term_eliminator.svg)

- The **motive** says what is produced for each `n`: a type, `motive(n)`. For a function into `Nat`, the motive is constant, `func(n) { Nat }`. For a proof, it is the statement: `func(n) { 0 + n == n }`. Because the motive may depend on `n`, the same eliminator gives recursion and induction.
- The **minor premises** handle the constructors: one for `Zero`, and one for `Succ`, which receives `k` and the result for `k`. That result is the *induction hypothesis*.
- The **major premise** is the value being taken apart.

The eliminator computes by **ι-reduction**: applied to a constructor, it reduces to the corresponding minor premise, called on the fields and on the eliminator applied to the recursive fields. Here is the same eliminator used twice, once to compute and once to prove:

```go
func double(n Nat) Nat { Nat.Rec(0, func(k, ih Nat) { ih + 2 }, n) }

#eval double(5) // 10

theorem ZeroAdd(n Nat) 0 + n == n {
	exact Nat.Rec[motive: func(n) { 0 + n == n }](Eq.Refl, func(k, ih) { CongrArg(Nat.Succ, ih) }, n)
}
```

In `ZeroAdd`, the minor premise for `Succ` gets `ih : 0 + k == k` and must prove `0 + (k + 1) == k + 1`, which is `Succ(0 + k) == Succ(k)` by computation; `CongrArg` lifts `ih` through `Succ`. Nobody writes `Nat.Rec` by hand in practice: `switch`, recursion, `cases`, and `induction` all produce it. Eliminators are also called *recursors*.

**See also:** [Motive](#motive), [Minor premise](#minor-premise), [Major premise](#major-premise), [ι-reduction](#ι-reduction-iota), [Induction](#induction), [Derived constant](#derived-constant).

### Embedding

As in Go, a struct field given only by its type, whose fields are *promoted*; in Goproof, also how one *type class* extends another (§6.7.3).

`type Item struct { Named; price Nat }` gives `Item` a field `Named`, and lets `item.name` stand for `item.Named.name`. Algebra needs more than Go: a ring is both an additive group and a multiplicative monoid, and both contain an underlying type with a zero or one. Goproof stores a structure reached through several embeddings once, so every path to a field leads to the same value.

```go
type Named struct {
	name String
}

type Item struct {
	Named
	price Nat
}

func apple() Item { Item{Named: {"apple"}, price: 3} }

theorem AppleName() apple.name == "apple" { rfl }
```

An interface that embeds another, as `Monoid` embeds `Magma` under *Type class*, gives every instance of the first an instance of the second.

**See also:** [Structure](#structure), [Type class](#type-class), [Projection](#projection).

### Environment

The declarations checked so far, held by the *kernel*.

The environment is a list of constants: definitions, theorems, axioms, inductive types with their constructors and eliminators, and the quotient primitives. The kernel's `Add` methods are the only way in, and each checks its declaration against the environment as it is: a declaration may use only what is already there. The elaborator orders a package's declarations so that this holds, and compiles recursive groups into non-recursive terms. The cache saves the environment's records, and replays them through the same checks.

**See also:** [Kernel](#kernel), [Closed term](#closed-term).

### Equation theorem

A theorem stating how a recursive function computes, generated for it: `add.Eq1`, `add.Eq2`, `add.Unfold` (§8.6).

A recursive function compiles to an expression with `BRecOn` or `WellFounded.Fix`, which is unpleasant to unfold by hand. So after the function is added, the elaborator proves one equation per leaf of its *case tree*, `f.Eq1`, `f.Eq2`, …, with the leaf's patterns on the left, and `f.Unfold`, which states `f(x) == body` for all arguments. `unfold f`, `simp f`, and `rewrite f.Eq2` use them.

```go
func add(m, n Nat) Nat {
	switch n {
	case Zero:    m
	case Succ(k): Succ(add(m, k))
	}
}

#check add.Eq1 // add.Eq1[m Nat]() add(m, 0) == m
#check add.Eq2 // add.Eq2[m, k Nat]() add(m, k + 1) == Nat.Succ(add(m, k))
```

Structural equations are proved by `rfl`; well-founded ones by `WellFounded.FixEq`, since unfolding `WellFounded.Fix` takes more than computation.

**See also:** [unfold](#unfold), [Structural recursion](#structural-recursion), [Case tree](#case-tree).

### η (eta)

The rule that a function is equal to `func(x) { f(x) }`, and a structure to the structure built from its fields.

η says that a value is determined by how it is used. A function `f` is used only by applying it, so `f ≡ func(x) { f(x) }`. A value `p` of a structure is used only through its fields, so `p ≡ Point{p.x, p.y}` (*structure η*). The kernel checks both as part of *definitional equality* (§8.3).

```go
type Point struct {
	x, y Int
}

theorem EtaFun(f Nat -> Nat) (func(n Nat) { f(n) }) == f { rfl }

theorem EtaStruct(p Point) Point{p.x, p.y} == p { rfl }
```

**See also:** [Definitional equality](#definitional-equality), [Function extensionality](#function-extensionality-funext).

### exact

A *tactic* that closes the *goal* with a given term.

`exact e` elaborates `e` with the target as its expected type, and fails if it has another type. It is the bridge from tactic proofs to *proof terms*: anything that can be written as a term can be finished with `exact`. Since a theorem's body is always a tactic block, a term proof is written `{ exact e }`.

```go
theorem Symm(a, b Nat, h a == b) b == a { exact Eq.Symm(h) }
```

**See also:** [apply](#apply), [Proof term](#proof-term).

### Excluded middle

The principle `p || !p` for every proposition `p`.

It is the heart of *classical logic* and of proof by contradiction. In Goproof it is not an axiom but a theorem, `Em` in `std/classical`, proved from the axiom of *choice* together with `Propext` and `Quot.Sound`, by Diaconescu's argument. For a *decidable* `p`, `p || !p` needs no axiom at all: the decision says which side holds.

**See also:** [Classical logic](#classical-logic), [Choice](#choice), [Decidable](#decidable).

### exists, existential

`exists(x A) P(x)`: some `x` of type `A` has property `P`. A proof is a *witness* and a proof that it has the property.

`exists(x A) P(x)` is the inductive proposition `Exists(func(x A) P(x))`, with one constructor `Exists.Intro(w, h)`, a *dependent pair*. It is proved by giving the witness, with the tactic `exists` or an anonymous constructor `{w, h}`, and used by taking it apart, which gives a name for the witness and its proof. Since it lives in `Prop`, the witness can be taken out only to prove something (*elimination from Prop*). Several variables nest: `exists(x, y Nat) x < y`.

```go
theorem Ex() exists(n Nat) n + n == 4 {
	exists 2
}

theorem Ex2(h exists(n Nat) n > 3) exists(m Nat) m > 2 {
	n, hn := h
	exists n
	omega
}
```

**See also:** [Witness](#witness), [Quantifier](#quantifier), [Dependent pair](#dependent-pair).

### Explicit argument

An argument written in parentheses at the call, as in Go.

Compare *implicit argument*, written in brackets and usually inferred. In `List.Cons(1, Nil)`, `1` and `Nil` are explicit; the element type `Nat` is implicit.

**See also:** [Implicit argument](#implicit-argument).

### Export

A file of a package's *kernel* declarations, with those of its imports, which a separate program checks again (§6.1, Export.md).

When the checker accepts a declaration, the kernel adds it to the *environment* and keeps a record of it: its name, type, and value, or its inductive types. The records, in order, are all that the kernel was asked to believe; the elaborator's other calls only asked it questions. `goproof export` writes them to a text file, `.gpx`, prelude included. `gpverify` reads such a file and replays every record through the kernel. It has no parser, elaborator, or cache.

So a proof can be shipped without its sources, and checked by a program that trusts only the kernel. A statement in an export means what the export's own definitions say. `gpverify -show` prints it, and `-expect` compares it with a reference: the export of the same statements, with `sorry` as their proofs.

**See also:** [Kernel](#kernel), [Trusted base](#trusted-base), [Axiom](#axiom).

## F

### False

The proposition with no proof.

`False` is an inductive type with no constructors, so no term has type `False` unless the hypotheses are contradictory. Its eliminator has no minor premises, so from a proof of `False` anything follows: *ex falso quodlibet*. A `switch` on a proof of `False` has no cases, and `exfalso` turns any goal into `False`. `!A` is `A -> False`: to prove "not A", assume `A` and derive `False`.

```go
theorem FromFalse(p Prop, h False) p { exact switch h {} }

theorem NotZeroEqOne() !(0 == 1) { intro h; contradiction }
```

**See also:** [True](#true), [Connective](#connective), [Soundness](#soundness).

### Field

As in Go, a named component of a structure; in Goproof, a field may hold a proof, and the fields of any constructor are also called fields.

A field's type may mention earlier fields, and may be a proposition, so a structure can bundle data with its properties: `type Pos struct { n Nat; h n > 0 }`. Fields are read by *projection*, `p.n`. The parameters of a constructor of an inductive type, as `left` and `right` of `Node(left, right Tree)`, are its fields too, named in patterns.

**See also:** [Structure](#structure), [Projection](#projection), [Constructor](#constructor).

### Free variable

A variable not bound in the term at hand, as `y` in `func(x Nat) { x + y }`.

A free variable refers to the *context*: a parameter or a hypothesis. A term is *closed* when it has none. Inside the kernel and the elaborator, free variables are *locals*: each carries its own name and type, so a term with free variables can be type checked without a separate context. The elaborator's *metavariables* are free variables too, ones it will later replace.

**See also:** [Binder](#binder), [Bound variable](#bound-variable), [Closed term](#closed-term).

### Function extensionality, funext

The principle that two functions that agree on every argument are equal.

`func(n Nat) { 0 + n }` and `func(n Nat) { n }` give equal results for every `n`, but are not *definitionally equal*: `0 + n` is stuck. Function extensionality says that they are equal anyway. In Goproof it is a theorem of the prelude, `Funext`, proved from `Quot.Sound`.

```go
theorem F() (func(n Nat) { 0 + n }) == (func(n Nat) { n }) {
	exact Funext(func(n) { n.ZeroAdd() })
}
```

In a tactic proof, `funext n` does the same step: it leaves the goal `0 + n == n` for a new variable `n` (§7.4). `simp` uses it to rewrite in the body of a function literal (§7.8).

**See also:** [η (eta)](#η-eta), [Quotient](#quotient-quot), [Axiom](#axiom).

## G

### generalizing

In `induction n generalizing m`, making the *induction hypothesis* hold for every `m`, not only the one in the goal (§7.5).

The induction hypothesis is the goal with `n` replaced by a smaller value, and with everything else fixed. When the recursive step needs it for another value of `m`, as in a function that changes `m` at each step, the fixed `m` is not enough. `generalizing m` moves `m` into the goal before induction, as a `forall`, so the hypothesis says `forall(m) …`, and introduces it again in each case.

```go
func addAcc(n, acc Nat) Nat {
	switch n {
	case 0:     acc
	case k + 1: addAcc(k, acc+1)
	}
}

theorem AddAcc(n, acc Nat) addAcc(n, acc) == n + acc {
	induction n generalizing acc {
	case Zero:        unfold addAcc; omega
	case Succ(k, ih): unfold addAcc; rewrite ih(acc + 1); omega
	}
}
```

Without `generalizing acc`, `ih` would speak of `addAcc(k, acc)`, but the step needs `addAcc(k, acc + 1)`.

**See also:** [Induction](#induction), [Induction hypothesis](#induction-hypothesis).

### Goal

What is still to be proved in a *tactic* proof: a *context* of hypotheses, and a *target* after `|-`.

A tactic proof starts with one goal, the theorem's statement with its parameters in the context, and ends when no goal is left. Each tactic works on the first goal, the *main goal*, and replaces it by zero or more simpler ones. Take this proof:

```go
theorem Swap(a, b Prop) a && b -> b && a {
	intro h
	x, y := h
	constructor
	{ exact y }
	{ exact x }
}
```

The *proof state*, the list of goals, after each step:

```
start          a Prop, b Prop                          |- a && b -> b && a
intro h        a Prop, b Prop, h a && b                |- b && a
x, y := h      a Prop, b Prop, h a && b, x a, y b      |- b && a
constructor    a Prop, b Prop, h a && b, x a, y b      |- b
               a Prop, b Prop, h a && b, x a, y b      |- a
exact y        a Prop, b Prop, h a && b, x a, y b      |- a
exact x        (no goals)
```

Behind the scenes, each goal is a *metavariable*, a hole in the *proof term* being built; each tactic fills one hole, perhaps with new holes in it. When none is left, the term, here `func(h) { switch h { case {x, y}: {y, x} } }` in effect, goes to the kernel. When a tactic fails, the error message shows the goals at that point, one hypothesis per line, as above.

![A small proof: the goals after each tactic, and the term they build.](figures/tactic_proof.svg)

**See also:** [Proof state](#proof-state), [Target](#target), [Context](#context), [Tactic](#tactic), [Proof term](#proof-term).

## H

### Header context

A position where `{` starts the block that follows, not a composite literal: a result type, an `if` condition, a `switch` scrutinee (§5.12).

Go has the same rule for `if`, `for`, and `switch`: in `if x == T{} {`, the parser cannot tell the literal from the block. Goproof has more such positions, since types and statements are expressions, as the result type of `func f() Point { … }`. In a header context a literal is parenthesized, except where the parser can tell it is one, as `Point{0, 0}.x` in a theorem statement.

**See also:** [Anonymous constructor](#anonymous-constructor).

### Heterogeneous equality, HEq

Equality of values whose types may differ: `HEq(a, b)` with `a : A` and `b : B`.

Ordinary equality `a == b` needs `a` and `b` of the same type. With *dependent types*, that is too strict: for `v : Vec[A](n)` and `w : Vec[A](m)`, even asking whether `v == w` is ill-typed unless `n ≡ m`. `HEq` allows the question, and holds only when the types turn out equal and the values too. It appears inside the elaborator, when a `switch` on an *inductive family* solves equations between dependent fields, and in `NoConfusion`. Users rarely write it; `HEq.ToEq` turns it into `==` when the types are the same.

**See also:** [Propositional equality](#propositional-equality), [NoConfusion](#noconfusion), [Inductive family](#inductive-family).

### Hole

`_` in a term: "infer this for me".

A hole becomes a *metavariable*, solved by *unification* from the rest of the term. `List.Cons[_](1, Nil)` leaves the element type to inference. A hole that nothing determines is an error that says what could not be inferred.

<!-- errors -->
```go
import "std/list"

func n() Nat { List.Cons(_, Nil).Length() } // ERROR "cannot infer"
```

**See also:** [Metavariable](#metavariable), [Unification](#unification), [sorry](#sorry).

### Hypothesis

A named proof in the *context* of a goal: a parameter like `h a <= b`, or a local definition like `h := lemma(x)`.

Hypotheses are the assumptions available at a point of a proof. They come from the theorem's parameters, from `intro`, from the fields that `cases` names, from *induction hypotheses*, and from local definitions. A hypothesis is used by name, as any variable: `exact h`, `rewrite h`, `h.left`, `f(h)`. Its value does not matter, only its type, by *proof irrelevance*.

**See also:** [Context](#context), [Goal](#goal), [Assumption](#assumption).

## I

### Iff

"If and only if", `A <-> B`: each implies the other.

`A <-> B` is the structure `Iff[A, B]` with two fields, `mp : A -> B` and `mpr : B -> A` (*modus ponens* and its reverse). It is proved by `constructor`, which leaves both directions, or by a literal `{f, g}`, and used through its fields. `rewrite` and `simp` rewrite with equivalences as with equations: `simp` through congruence lemmas, with no axiom, and `rewrite` through `Propext`.

```go
theorem AndSwap(a, b Prop) a && b <-> b && a {
	constructor
	{ intro {x, y}; exact {y, x} }
	{ intro {y, x}; exact {x, y} }
}
```

**See also:** [Connective](#connective), [Propositional extensionality](#propositional-extensionality-propext).

### Implicit argument

An argument written in brackets `[...]` and usually inferred, like the type arguments of Go generics (§5.3).

Go infers `T` in `Max[T](a, b T)` from the arguments. Goproof does the same for every bracket parameter, whether it is a type, a number, or a proof: the elaborator makes a *metavariable* for it and solves it by *unification* with the argument types and the expected type. Implicit parameters are what make dependent types bearable: `Vec.Cons[A, n](x, xs)` is written `Cons(x, xs)`, since `A` and `n` follow from the type of `xs`.

```go
import "std/list"

#check List.Length // List.Length[u Level, A Type(u)](xs List[A]) Nat

func n() Nat { List.Length[Nat](List.Nil) } // A given in brackets
func m() Nat { List.Cons(1, Nil).Length() } // A inferred
```

Implicit arguments are given positionally in brackets before the explicit ones, `f[Nat](x)`, or by name, `xs.Foldr[B: Nat](…)`.

**See also:** [Explicit argument](#explicit-argument), [Instance-implicit argument](#instance-implicit-argument), [Unification](#unification), [Metavariable](#metavariable).

### Impredicative

A property of `Prop`: a proposition may quantify over all propositions, or over any type, and still be a proposition.

`forall(p Prop) p -> p` quantifies over every proposition, itself included, yet it is in `Prop`. Types are not like that: `func(A Type) A -> A` is not in `Type` but in `Type(1)`, one universe up, or `Type` would contain itself, and the logic would be inconsistent. The kernel's rule is that a function type into `Sort(v)` lives in `Sort(imax(u, v))`, where `imax(u, 0) = 0`: when the result is a proposition, so is the whole (§8.3).

```go
#check forall(p Prop) p -> p // func(p Prop) p -> p : Prop
#check func(A Type) A -> A   // func(A Type) A -> A : Type(1)
```

Impredicativity makes `Prop` convenient: a statement about all predicates is still a statement. It is safe because proofs are *irrelevant*.

**See also:** [Prop](#prop), [Universe](#universe), [Level](#level).

### Index

A parameter of an *inductive family* that may differ between *constructors*: the length `n` of `Vec[A](n)`.

An inductive type's arguments are of two kinds. *Parameters*, in brackets, are the same in every constructor: `A` in `Vec[A]`. Indices, in parentheses after `inductive`, are chosen by each constructor: `Vec.Nil` has index `0`, `Vec.Cons(x, xs)` has index `n + 1` where `xs` has `n`. So the index describes the value, and the type `Vec[A](3)` holds only vectors of length three. The figure under *Inductive family* shows both.

When a `switch` or `cases` splits a value whose type has indices, each case learns what the index is: in the `Cons` case of `v : Vec[A](m)`, `m` is `n + 1`. Constructors whose index cannot match are left out.

**See also:** [Inductive family](#inductive-family), [Parameter](#parameter), [Refinement](#refinement).

### Induction

Proving a statement for all values of an *inductive type* by proving it for each *constructor*, assuming it for the smaller values.

For `Nat`: prove `P(0)`, and prove `P(k + 1)` assuming `P(k)`. Then `P(n)` holds for every `n`, since every `n` is built from `0` by finitely many `Succ`s. The same works for any inductive type: for lists, prove `P(Nil)`, and `P(Cons(x, t))` assuming `P(t)`; for trees, assume it for both subtrees.

![Induction on expressions: a property of the subtrees gives the property of the tree.](figures/tut_induction.svg)

In Goproof, induction is the tactic `induction`, or recursion in a theorem: a theorem that calls itself on a smaller value is a proof by induction, checked for *termination* like a function. Both compile to the *eliminator*.

```go
import "std/list"

var [A Type]

theorem AppendNil(xs List[A]) xs.Append(Nil) == xs {
	induction xs {
	case Nil:            rfl
	case Cons(x, t, ih): unfold List.Append; rewrite ih
	}
}
```

**See also:** [Induction hypothesis](#induction-hypothesis), [Eliminator](#eliminator), [generalizing](#generalizing), [Case analysis](#case-analysis).

### Induction hypothesis

In a proof by *induction*, the assumption that the statement holds for the smaller value; `ih` in `case Succ(k, ih):`.

In the case for a constructor with recursive fields, the tactic `induction` adds one hypothesis per recursive field: the target with the variable replaced by the field. In the example under *Induction*, the case `Cons(x, t)` has `ih : t.Append(Nil) == t`, and must prove `Cons(x, t).Append(Nil) == Cons(x, t)`. In the *eliminator*, the induction hypothesis is the argument the minor premise receives for each recursive field.

**See also:** [Induction](#induction), [Minor premise](#minor-premise), [generalizing](#generalizing).

### Inductive family

An *inductive type* with *indices*, which defines a whole family of types at once: `Vec[A](n)` for every `n`, or `Even(n)` for every `n`.

An inductive family is defined by constructors whose result types choose the index. Here are two, a data type and a predicate:

```go
type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

type Even inductive(n Nat) Prop {
	Zero            : Even(0)
	Step(h Even(n)) : Even(n + 2)
}
```

![Inductive families: Vec[A](n) and Even(n), one type for each index.](figures/term_vec_family.svg)

`Vec[A](n)` is the type of lists of exactly `n` elements of `A`. `A` is a *parameter*: fixed. `n` is an *index*: `Nil` makes it `0`, and `Cons` adds one. So the type of a vector tells its length, and a function can demand a non-empty one:

<!-- continue -->
```go
func head[A Type, n Nat](v Vec[A](n + 1)) A {
	switch v {
	case Cons(x, _): x
	}
}
```

There is no `Nil` case: `Nil` has index `0`, which is never `n + 1`, so the `switch` leaves it out. The elaborator proves this with `NoConfusion`, which says that `0 == n + 1` is impossible.

`Even(n)` is an *inductive predicate*: a value of `Even(n)` is a proof that `n` is even, built by the rules `Zero` and `Step`. `Even(4)` holds because `Step(Step(Zero))` has that type. `Even(1)` has no constructor that could build it, so a proof of it is impossible, and `cases` on one leaves no goals:

<!-- continue -->
```go
theorem Even4() Even(4) { exact Even.Step(Even.Step(Even.Zero)) }

theorem NotEven1() !Even(1) { intro h; cases h }
```

**See also:** [Index](#index), [Parameter](#parameter), [Inductive predicate](#inductive-predicate), [Dependent type](#dependent-type), [NoConfusion](#noconfusion), [Heterogeneous equality](#heterogeneous-equality-heq).

### Inductive predicate

An inductive type in `Prop`, defining a property by rules: `Even(0)`, and `Even(n + 2)` from `Even(n)`.

Each constructor is a rule of inference, and a proof is a finite derivation tree of rules. The property holds exactly for the values that some derivation reaches. This is how relations such as "is sorted", "is a permutation of", or "evaluates to" are usually defined. Proofs about them go by *induction* on the derivation, or by *case analysis*, which asks which rule could have produced it. See *Inductive family* for `Even`.

Since an inductive predicate is in `Prop`, it eliminates only into `Prop` (*elimination from Prop*), and has no `BRecOn`. A theorem may still recurse on a proof of one, through `T.Rec`, on its immediate subproofs (§6.9).

**See also:** [Inductive family](#inductive-family), [Predicate](#predicate), [Induction](#induction).

### Inductive type

A type defined by its *constructors*, possibly recursively (§6.7.2).

```go
type Tree[A Type] inductive {
	Leaf
	Node(left Tree[A], value A, right Tree[A])
}
```

An inductive type is like a tagged union whose variants may contain the type itself, with two guarantees. Every value is built by finitely many constructors, so recursion on it ends and *induction* over it is valid. And values built differently are different. From the declaration, the kernel generates the *eliminator* `T.Rec`, and the elaborator the *derived constants*. `Nat`, `List`, `Bool`, `Eq`, `And`, `Or`, `Exists`, and `False` are all inductive types; a `struct` is one with a single constructor.

The kernel accepts a declaration only if the type occurs *strictly positively* in its constructors, and the fields fit in its universe. Variants are *inductive families* (with indices), *mutual inductive types*, and *nested inductive types*.

**See also:** [Constructor](#constructor), [Eliminator](#eliminator), [Positivity](#positivity), [Structure](#structure), [Inductive family](#inductive-family).

### Injectivity of constructors, injection

The fact that a constructor gives equal values only from equal fields: `Succ(m) == Succ(n)` implies `m == n`.

Values of an *inductive type* built differently are different, and the same constructor keeps its fields apart. Both facts come from `T.NoConfusion`. The tactic `injection h` turns a hypothesis `h` that equates two applications of one constructor into equations of their fields, and closes the goal if the constructors differ (§7.4).

```go
theorem SuccInj(m, n Nat, h Nat.Succ(m) == Nat.Succ(n)) m == n {
	injection h as hmn
	exact hmn
}
```

**See also:** [NoConfusion](#noconfusion), [Constructor](#constructor), [Substitution, subst](#substitution-subst).

### Instance

A declared implementation of a *type class* for a type: `instance NatMul Monoid[Nat] { … }` (§6.8).

In Go, a type satisfies an interface by having its methods. In Goproof an instance is declared, with a name, because it must also prove the class's laws, and because a type may have several instances of one class, as `Nat` is a monoid under `+` and under `*`. An instance is an ordinary value of the class's structure type, found by *instance resolution* when needed. An instance may have parameters, so that one declaration covers a family: `[A Monoid] Monoid[List[A]]`. See *Type class* for an example.

**See also:** [Type class](#type-class), [Instance resolution](#instance-resolution), [Instance-implicit argument](#instance-implicit-argument).

### Instance-implicit argument

A bracket argument whose type is a class, found by *instance resolution* rather than by unification: `[M Monoid]` (§5.3).

`func square[M Monoid](a M) M` takes the type `M` as an implicit argument, and an instance of `Monoid[M]` as an instance-implicit one; `[M Monoid]` is short for `[M Type, _ Monoid[M]]`. At a call `square(7)`, unification finds `M := Nat`, and resolution finds the instance. Inside `square`, the instance is a local, available to resolution for `op` and `one`. This is how Goproof's operators work: `a + b` takes an instance of `Add`.

**See also:** [Instance resolution](#instance-resolution), [Implicit argument](#implicit-argument), [Type class](#type-class).

### Instance resolution

The elaborator's search for an *instance* of a type class (§6.8).

When an instance-implicit argument is needed, say `Monoid[Nat]`, the elaborator searches, depth-first with backtracking: first the instance parameters in scope, then the declared instances, then those derived from them by *embedding*. A candidate with parameters, as `[A Monoid] Monoid[List[A]]`, gives new problems, solved recursively. Of several candidates, the order is fixed: higher priority first, then the more specific type, then the instance of the package closer to the use, then declared before derived. Source order never matters.

![The order of instance resolution.](figures/resolution.svg)

Resolution is part of the untrusted elaborator, and its result is an ordinary term. A wrong choice can only cause a type error, never an unsound proof.

**See also:** [Instance](#instance), [Type class](#type-class), [Elaborator](#elaborator).

### intro

A *tactic* that moves the premises of the *target* into the *context*: for `A -> B`, assume `A` and prove `B`.

For a target `forall(x T) P(x)`, `intro x` adds `x : T` to the context and leaves `P(x)`; for `A -> B`, `intro h` adds `h : A` and leaves `B`; for `!A`, which is `A -> False`, it leaves `False`. This is how one proves an implication: "suppose `A`; then …". A pattern `{…}` destructures at the same time. In the proof term, `intro` builds a function literal, whose body the rest of the proof provides.

```go
theorem I1(a, b Prop) a && b -> b && a {
	intro {ha, hb}
	exact {hb, ha}
}
```

**See also:** [revert](#revert), [Goal](#goal), [Delayed assignment](#delayed-assignment).

### ι-reduction (iota)

Computation of an *eliminator* applied to a *constructor*: how a `switch` on a known value takes its case.

`Nat.Rec(z, s, Succ(k))` reduces to `s(k, Nat.Rec(z, s, k))`: the minor premise for `Succ`, called on the field `k` and on the recursion for `k`. `Nat.Rec(z, s, 0)` reduces to `z`. Since `switch` and recursion compile to eliminators, ι is what makes them compute; it is the step marked ι under *Reduction*. Natural number literals take part: `3` counts as `Succ(2)`. Two refinements: for `Eq` and similar types, the kernel reduces on any proof of the right type (*K-like reduction*); and to reduce on a proof of `Acc`, it unfolds theorems (§8.3).

**See also:** [Eliminator](#eliminator), [Reduction](#reduction), [K-like reduction](#k-like-reduction).

## K

### Kernel

The small, trusted part of the checker that checks every declaration (Kernel.md).

The kernel is a type checker for the *core language*. Given a declaration, it infers the type of its value, checks that it is *definitionally equal* to the stated type, and adds the declaration to the *environment*. For an inductive type, it checks *positivity* and universes, and generates the *eliminator*. That is all: about 3,500 lines of Go, with no unification, no tactics, no type classes, no termination checker.

So if the kernel accepts a proof, the proof is correct, whatever the rest of the checker did, provided the kernel itself is correct and the axioms are consistent. Keeping the kernel small keeps that proviso credible. The cache does not bypass it: declarations loaded from cache are checked again.

**See also:** [Trusted base](#trusted-base), [Elaborator](#elaborator), [Core language](#core-language), [Soundness](#soundness).

### K-like reduction

A kernel rule that lets equality proofs compute even when they are not literally `Eq.Refl` (§8.4).

`Eq.Rec`, the eliminator of `==`, would normally reduce only on the constructor `Eq.Refl`. But a proof `h : a == a` may be a variable or a theorem, which does not reduce to `Eq.Refl`; computation through it would get stuck. For a type in `Prop` with one constructor without fields, as `Eq`, the kernel therefore reduces the eliminator on any proof whose type matches the constructor's: if `h : a == a`, it is treated as `Eq.Refl`. By *proof irrelevance*, it might as well be. The name comes from Streicher's axiom K.

**See also:** [ι-reduction](#ι-reduction-iota), [Proof irrelevance](#proof-irrelevance).

## L

### Lemma

A *theorem*, usually a small one used to prove others.

Goproof has no separate `lemma` keyword; every lemma is a `theorem`. By convention, lemmas about a type are methods on it, so they read `n.AddComm(m)` and are found in the type's namespace.

**See also:** [Theorem](#theorem), [Method](#method).

### Let

A local definition, `x := e`: a name whose value stays visible to the type checker.

A `let` names a value inside a term. Unlike a function parameter, its value is known, so the checker may replace `x` by `e` when it needs to: *ζ-reduction*. In tactic proofs, a local definition of data is a `let`, while one of a proof is a *hypothesis* whose value is forgotten, since only its type matters.

```go
func f(n Nat) Nat {
	m := n * n
	m + m
}

theorem FDef(n Nat) f(n) == n*n + n*n { rfl }
```

**See also:** [ζ-reduction](#ζ-reduction-zeta), [Hypothesis](#hypothesis).

### Level

A number that indexes the *universes*: `Prop` is `Sort(0)`, `Type` is `Sort(1)`, `Type(1)` is `Sort(2)` (§5.2).

Levels are a small language of their own: literals, *level parameters* such as `u`, `u + 1`, `max(u, v)`, and `imax(u, v)`. `max` gives the universe of a pair of types from two universes. `imax(u, v)` is `0` when `v` is `0`, and `max(u, v)` otherwise; it is the level of a function type, and makes `Prop` *impredicative*. Level parameters are declared first in brackets, `[u Level, A Sort(u)]`, and are almost always inferred.

**See also:** [Universe](#universe), [Universe polymorphism](#universe-polymorphism), [Sort](#sort).

## M

### Major premise

In an *eliminator*, the value being taken apart.

In `Nat.Rec(z, s, n)`, the major premise is `n`. ι-reduction happens when it is a constructor; when it is a variable, the eliminator is stuck. The figure under *Eliminator* names all the parts.

**See also:** [Eliminator](#eliminator), [Minor premise](#minor-premise).

### Measure

A value that decreases at each recursive call, proving that the recursion ends, as `b` in `gcd(a, b)` (§6.9).

A measure maps the arguments of a function to a type with a *well-founded* order: `Nat` with `<`, tuples of measures ordered lexicographically, or a type with a `WellFoundedRelation` instance. If every recursive call makes it smaller, the calls cannot go on forever. The measure is given with `decreasing`; the Ackermann function needs a pair:

```go
func ack(m, n Nat) Nat decreasing {m, n} {
	switch m, n {
	case 0, _:         n + 1
	case k + 1, 0:     ack(k, 1)
	case k + 1, j + 1: ack(k, ack(k+1, j))
	}
}

#eval ack(2, 3) // 9
```

Each call makes `{m, n}` smaller in the lexicographic order: either `m` decreases, or `m` stays and `n` decreases.

**See also:** [Well-founded recursion](#well-founded-recursion), [decreasing](#decreasing).

### Metavariable

An unknown term the elaborator must find: an *implicit argument*, a *hole*, an instance, a *goal*. Printed as `?A`.

When the elaborator meets `List.Cons(1, Nil)`, it does not yet know the element type, so it creates a metavariable `?A`, and continues. Checking `1 : ?A` assigns `?A := Nat`, by *unification*. Each metavariable records its type, its context, and where it came from, for error messages. Goals of a tactic proof are metavariables that only tactics may assign. Before a declaration goes to the kernel, every metavariable must be assigned and replaced by its value; one that is not gives an error such as "cannot infer the implicit argument A of List.Nil".

**See also:** [Unification](#unification), [Hole](#hole), [Goal](#goal), [Delayed assignment](#delayed-assignment).

### Method

As in Go, a function declared with a receiver, `func (xs List[A]) len() Nat`, called as `xs.len()` (§6.5).

A method lives in the namespace of its receiver's type, `List.len`, and `xs.len()` is `List.len(xs)`. Unlike Go, a method may be declared on a type of another package, and theorems may be methods too. So the laws of a type are found where its operations are: `n.AddComm(m)` proves `n + m == m + n`, and `h.Symm()` turns `a == b` into `b == a`.

```go
theorem Comm(a, b Nat) a + b == b + a { exact a.AddComm(b) }
```

**See also:** [Namespace](#namespace), [Lemma](#lemma).

### Minor premise

In an *eliminator*, the function that handles one *constructor*.

`Nat.Rec` has two: the value for `Zero`, and the function for `Succ`, which receives `k` and the *induction hypothesis* for `k`. A `switch` case becomes a minor premise of `CasesOn`; a case of `induction`, a minor premise of `T.Rec`. See the figure under *Eliminator*.

**See also:** [Eliminator](#eliminator), [Major premise](#major-premise), [Motive](#motive).

### Motive

In an *eliminator*, the statement being proved for each value, or the type being computed.

The motive is a function from the value (and the indices) to a type. For `double` it is `func(n) { Nat }`; for a proof of `0 + n == n` by induction, `func(n) { 0 + n == n }`. Each minor premise must produce the motive at its constructor, and the eliminator returns the motive at the major premise. Finding the motive is the hard part of using an eliminator; the elaborator does it from the goal or the expected type, *generalizing* what depends on the value.

**See also:** [Eliminator](#eliminator), [Induction](#induction).

### Mutual inductive types

Types defined together, each referring to the other, like a tree and a forest of trees.

Declarations that refer to each other form a group, as in Go, and types in a group are mutually inductive (§6.7.2). They share their parameters and universe, and the kernel generates one eliminator per type, each with a motive and minor premises for the whole group. Functions on them are usually *mutually recursive*.

```go
type Rose inductive {
	Node(label Nat, children Forest)
}

type Forest inductive {
	Nil
	Cons(t Rose, rest Forest)
}

func (t Rose) size() Nat {
	switch t {
	case Node(_, cs): cs.size() + 1
	}
}

func (f Forest) size() Nat {
	switch f {
	case Nil:        0
	case Cons(t, r): t.size() + r.size()
	}
}
```

**See also:** [Nested inductive type](#nested-inductive-type), [Mutual recursion](#mutual-recursion).

### Mutual recursion

Functions that call each other, as `Rose.size` and `Forest.size` under *Mutual inductive types*.

Goproof finds mutual recursion from references, as Go resolves declarations in any order: declarations that refer to each other form a recursive group (§6.2). The group must terminate as a whole. Structurally, every member recurses on a type of one mutual inductive group, and they compile together through the group's `BRecOn`. Otherwise every member has a `decreasing` measure of one type, and they compile together through `WellFounded.Fix`.

**See also:** [Mutual inductive types](#mutual-inductive-types), [Structural recursion](#structural-recursion), [Termination](#termination).

## N

### Namespace

The names that belong to a type or a function: `Nat.Succ`, `List.Length`, `add.Eq1`.

A type's namespace holds its constructors, its eliminator and derived constants, and its methods. A function's holds its equation theorems. An interface's members are both package-level names and in its namespace, `Magma.op`. Different types may have constructors of the same name, `List.Nil` and `Vec.Nil`; where the expected type is known, the name may be written without the type.

**See also:** [Method](#method), [Constructor](#constructor).

### Natural number

A number `0, 1, 2, …`: Goproof's `Nat`, with no upper bound.

`Nat` is the inductive type with constructors `Zero` and `Succ(n)`, so `3` is `Succ(Succ(Succ(Zero)))`, and induction on `Nat` is the familiar mathematical induction. The kernel represents literals as big integers and computes arithmetic on them directly, so `2^100` is fast. Subtraction is truncated: `n - m` is `0` when `m > n`, since there are no negative naturals; `n / 0` is `0`. For negative numbers, use `Int`.

```go
#eval 3 - 5      // 0
#eval Int(3) - 5 // Int.NegSucc(1)
```

**See also:** [Inductive type](#inductive-type), [Induction](#induction), [omega](#omega).

### Nested inductive type

A type that occurs inside another type in its own constructors, as `Node(children List[T])` (§6.7.2).

A tree with any number of children is naturally `Node(label Nat, children List[T])`. The kernel does not accept this directly: positivity cannot see inside `List`. The elaborator turns the nested occurrence into an auxiliary type, a copy of `List` specialized to `T`, named `T.List`, and declares the two as *mutual inductive types*. Messages still show `List[T]`, and conversions `T.List.ToList` and `T.List.OfList` connect the copy with real lists.

```go
type T inductive {
	Node(label Nat, children List[T])
}

func (t T) size() Nat {
	switch t {
	case Node(_, cs): cs.size() + 1
	}
}

func (cs T.List) size() Nat {
	switch cs {
	case Nil:        0
	case Cons(t, r): t.size() + r.size()
	}
}
```

**See also:** [Mutual inductive types](#mutual-inductive-types), [Positivity](#positivity).

### NoConfusion

A *derived constant* proving that *constructors* are distinct and injective: `Zero != Succ(n)`, and `Succ(a) == Succ(b)` gives `a == b`.

`T.NoConfusion(h)`, for `h : v1 == v2`, proves `T.NoConfusionType(P, v1, v2)`, a type that computes by the constructors of `v1` and `v2`. If they are the same constructor, it is "from the equality of the fields, `P` follows"; if they are different, it is just `P`, for any `P`, so different constructors yield anything, `False` included. The elaborator uses it to rule out impossible cases in a `switch` on an *inductive family*; `simp`, `contradiction`, and `cases` use it on equations between constructors.

```go
theorem SuccInj(a, b Nat, h Nat.Succ(a) == Nat.Succ(b)) a == b {
	exact Nat.NoConfusion(h, func(e) { e })
}
```

**See also:** [Derived constant](#derived-constant), [Constructor](#constructor), [Inductive family](#inductive-family).

### Normal form

A term that cannot be reduced further. `#reduce` prints it.

A term is in normal form when no rule of *reduction* applies anywhere in it, under binders and in arguments too. The order of reductions does not change the result. Since every Goproof function terminates, a closed term of a data type, as `Nat`, reaches a normal form, which is a value; it may take very long. (As in Lean, contrived terms that reduce proofs of `Acc` can be exceptions.) The kernel rarely needs the normal form: to compare terms, it reduces only as far as *whnf*, the head.

**See also:** [Reduction](#reduction), [whnf](#whnf).

## O

### omega

A *tactic* that proves goals of linear arithmetic over `Nat` and `Int`, such as `x < y -> x + 1 <= y` (§7.8).

`omega` collects the hypotheses and the negation of the goal: sums, differences, multiples by literals, division and remainder by literals, comparisons, and the connectives between them. Other subterms are *atoms*. It turns natural numbers into non-negative integers, splits truncated subtraction and disjunctions into cases, and looks for a contradiction by Fourier–Motzkin elimination, which combines inequalities to eliminate variables one by one. The combination it finds is a *certificate*, checked by the kernel through the prelude's `CheckSound` (*reflection*).

![How omega proves a goal by reflection.](figures/omega.svg)

```go
theorem Om(x, y Int, h x < y) x + 1 <= y { omega }

theorem Om2(n Nat, h n % 2 == 1) n != 0 { omega }
```

`omega` is complete for most goals met in practice, but not all: like Lean's, it lacks the "dark and grey shadows" of the full Omega test. It knows nothing about multiplication of variables, which are atoms. It also proves the default *decreasing* obligations.

**See also:** [Certificate](#certificate), [Reflection](#reflection), [Atom](#atom), [decide](#decide).

### Opaque

Not unfolded: theorems are opaque, since only their statements matter.

By *proof irrelevance*, any proof of a proposition is as good as any other, so the kernel never looks inside a theorem when it checks types or definitional equality. This keeps checking fast and proofs independent of each other: changing a proof cannot break a theorem that uses it. The one exception is computation through well-founded recursion, where the kernel unfolds the proof that a recursion terminates, at the point where `Acc.Rec` must meet the constructor `Acc.Intro` (§8.3). Functions, on the other hand, are transparent: they unfold by *δ-reduction*.

**See also:** [Theorem](#theorem), [Proof irrelevance](#proof-irrelevance), [δ-reduction](#δ-reduction).

## P

### Parameter

As in Go, a function's parameter; and, of an *inductive type*, a bracket argument fixed for the whole type, as `A` in `List[A]`.

The parameters of an inductive type are the same in every constructor, and in every recursive occurrence: a `List[A]` contains only `List[A]`s. Constructors take them as implicit arguments. *Indices* are the arguments that may vary. The distinction matters to the eliminator: the motive does not depend on parameters, but does on indices.

**See also:** [Index](#index), [Inductive family](#inductive-family), [Variable](#variable-var).

### Partial application

Applying a function to some of its arguments: `add(1)` is a function `Nat -> Nat`.

Because functions are *curried*, applying a function of two arguments to one gives a function of the remaining one. There is no special syntax: `f(a)` where `f` takes two arguments is simply a value of the function type `B -> C`.

```go
import "std/list"

func add(a, b Nat) Nat { a + b }

#eval List[Nat]{1, 2, 3}.Map(add(10)) // {11, 12, 13}
```

**See also:** [Currying](#currying).

### Pattern

The left side of a `switch` case, such as `Succ(k)` or `Cons(x, _)`, which matches values and names their parts (§5.11).

A pattern is built from constructors, variables, `_`, literals, `{…}` for single-constructor types and lists, and `p + k` for natural numbers. A variable matches anything and names it. Cases are tried in order, and the cases together must cover every value. The same patterns appear in `cases` and `induction` clauses, in *destructuring*, and in `intro {…}`. The elaborator compiles patterns to a *case tree*.

```go
func pairs(xs List[Nat]) Nat {
	switch xs {
	case Cons(x, Cons(y, _)): x + y
	case {x}:                 x
	case {}:                  0
	}
}
```

**See also:** [Case tree](#case-tree), [Case analysis](#case-analysis), [Refinement](#refinement).

### Pi type

See [Dependent function type](#dependent-function-type).

### Positivity

A rule on *inductive types*: the type may not occur to the left of an arrow in its own constructors (§8.4).

Without it, the logic would be inconsistent. Suppose `type Bad inductive { Mk(f func(Bad) Nat) }` were allowed. A function `func self(b Bad) Nat { switch b { case Mk(f): f(b) } }` applies `b`'s own function to `b`, and `self(Mk(self))` runs forever. A type that admits a non-terminating term proves `False`. So the kernel requires each field's type to be either free of the types being defined, or a function type whose *result* is one of them and whose argument types do not mention them. This is *strict* positivity.

![Where an inductive type may occur in its own constructors.](figures/term_positivity.svg)

<!-- errors -->
```go
type Bad inductive {
	Mk(f func(Bad) Nat) // ERROR "non-positive"
}
```

A nested occurrence, `List[T]`, is positive if `List` uses its parameter positively; the elaborator checks this by turning it into a *mutual* type.

**See also:** [Inductive type](#inductive-type), [Nested inductive type](#nested-inductive-type), [Soundness](#soundness).

### Predicate

A function returning a proposition: `func IsZero(n Nat) Prop`, or an *inductive predicate*.

A predicate on `A` is a property that values of `A` may have; `P(x)` is the proposition that `x` has it. Predicates can be defined by functions, as below, or inductively, by rules. The type `func(A) Prop` is aliased `Set[A]` in §6.7.1: a predicate is the set of values it holds for.

```go
func IsZero(n Nat) Prop { n == 0 }

theorem ZeroIsZero() IsZero(0) { exact Eq.Refl }
```

**See also:** [Inductive predicate](#inductive-predicate), [Proposition](#proposition).

### Prelude

The package `std/prelude`, whose names every package sees without importing: `Nat`, `List`, `Eq`, `&&`, the classes of operators (§6.13).

Like Go's predeclared identifiers, the prelude is a universe block around every package. It defines the basic types and connectives, the classes behind operators and numerals, the instances for `Nat`, `Int`, and `Bool`, the laws of `Nat` and `Int`, well-founded recursion, and the library that the automation tactics need, since their proofs must work in every package. It uses no axioms but `Quot.Sound`, in `Funext`.

**See also:** [Type class](#type-class), [omega](#omega).

### Projection

Selecting a field of a structure: `p.x`, `h.left`.

In the core, a field of a structure is a primitive projection `e.i`, the `i`th field, rather than a function defined by `CasesOn`. Projection of a constructor reduces to the field, and with *structure η*, `p ≡ Point{p.x, p.y}`. `h.left` and `h.right` project a proof of `A && B`, and `h.mp` and `h.mpr` one of `A <-> B`.

**See also:** [Structure](#structure), [Field](#field), [η (eta)](#η-eta).

### Prop

The *universe* of *propositions*: a value of type `Prop` is a statement, and a value of that statement is its proof.

`Prop` is `Sort(0)`, at the bottom of the universes. It has two special properties. It is *impredicative*: a `forall` over anything with a propositional body is a proposition. And it is *proof irrelevant*: any two proofs of a proposition are definitionally equal. In return, a proof can be taken apart only to prove another proposition (*elimination from Prop*). Together these make `Prop` the logic, and `Type` the programs.

```go
#check 2 + 2 == 4    // 2 + 2 == 4 : Prop
#check Eq.Refl[_, 4] // Eq.Refl : 4 == 4
```

**See also:** [Proposition](#proposition), [Proof irrelevance](#proof-irrelevance), [Impredicative](#impredicative), [Universe](#universe).

### Proof

A term whose type is a proposition.

By the *Curry–Howard correspondence*, to prove `P` is to write a term of type `P`. The term may be written directly, as `Eq.Symm(h)` or `{ha, hb}`, or built by *tactics* in a `proof { … }` block or a theorem body. Either way the kernel checks the same thing: that the term has the type. A proof is never run; only its existence matters.

**See also:** [Proof term](#proof-term), [Tactic](#tactic), [Proposition](#proposition).

### Proof irrelevance

The principle that any two proofs of the same proposition are equal: only *that* something is proved matters, not how.

In Goproof it is part of *definitional equality*: if `p` and `q` both have type `P`, and `P : Prop`, then `p ≡ q` (§8.3). It lets a structure contain a proof without making equality on the structure harder: two `Pos` values with the same `n` are equal whatever their proofs. It is why theorems are *opaque*, and why a proof cannot be taken apart to compute data (*elimination from Prop*).

```go
type Pos struct {
	n Nat
	h n > 0
}

theorem PosEq(a, b Pos, e a.n == b.n) a == b {
	cases a
	cases b
	var e2 n == n' = e
	cases e2
	rfl
}
```

After `cases e2`, both values are `Pos.Mk(n, …)`, with two proofs of `n > 0`. They need not be the same proof: `rfl` succeeds by proof irrelevance.

**See also:** [Prop](#prop), [Opaque](#opaque), [Elimination from Prop](#elimination-from-prop).

### Proof state

The list of *goals* during a tactic proof (§7.1).

Each tactic transforms the proof state: it closes the main goal, replaces it by new goals, or changes its context. Combinators save and restore it: `try { … }` gives up the changes of a block that fails. The proof is done when the state is empty. See *Goal* for a proof traced step by step.

![Goals before and after constructor and cases.](figures/goals.svg)

**See also:** [Goal](#goal), [Tactic](#tactic).

### Proof term

The term a tactic proof builds, which the kernel checks.

Tactics are a way to write terms. `intro` builds a function literal, `exact e` puts in `e`, `constructor` applies a constructor, `cases` builds a `CasesOn`, `induction` an eliminator, `rewrite` an `Eq.Rec`. The finished term, with every goal filled in, goes to the kernel like the body of any declaration. So tactics need not be trusted, and the term can be printed with `#print`.

**See also:** [Proof](#proof), [Tactic](#tactic), [Goal](#goal).

### Propositional equality

Equality as a proposition, `a == b`, which may need a proof.

`a == b` is the inductive type `Eq(a, b)`, with one constructor `Eq.Refl : a == a`. So `a == b` can be proved directly only when `a` and `b` are *definitionally equal*; otherwise it needs a proof by other means, as induction. With `add` as under *Structural recursion*, `add(n, 0) == n` holds by computation, while `add(0, n) == n` needs induction, though both are true. Equations are used by `rewrite`, which replaces one side by the other, and by `simp`. The eliminator of `Eq` is substitution: from `a == b` and `P(a)`, conclude `P(b)`.

**See also:** [Definitional equality](#definitional-equality), [rewrite](#rewrite), [rfl](#rfl), [Heterogeneous equality](#heterogeneous-equality-heq).

### Propositional extensionality, Propext

The axiom that equivalent propositions are equal: from `a <-> b`, conclude `a == b` (§8.7).

<!-- fragment -->
```go
axiom Propext[a, b Prop](h a <-> b) a == b // std/logic
```

Without it, `a <-> b` lets one convert proofs back and forth, but not replace `a` by `b` everywhere, as inside another type. `rewrite` with an equivalence uses `Propext`, so it needs `std/logic` imported. `simp` rewrites with equivalences through congruence lemmas instead, and needs no axiom.

**See also:** [Axiom](#axiom), [Iff](#iff), [rewrite](#rewrite).

### Proposition

A statement that may be true or false; in Goproof, a type in `Prop`.

`2 + 2 == 4`, `forall(n Nat) n + 0 == n`, and `1 == 2` are propositions; the first two have proofs, the third does not. A proposition is true when it has a proof, that is, when the type is inhabited. Propositions are built from equations, comparisons, *predicates*, *connectives*, and *quantifiers*. Being a term, a proposition can be passed to functions, returned, stored in structures, and computed.

**See also:** [Prop](#prop), [Proof](#proof), [Curry–Howard correspondence](#curryhoward-correspondence).

## Q

### Quantifier

`forall` ("for every") and `exists` ("for some") (§5.4).

`forall(x T) P(x)` is a *dependent function type*: a proof is a function that gives, for every `x`, a proof of `P(x)`. `exists(x T) P(x)` is a *dependent pair*: a witness and its proof. Several variables nest, `forall(x, y Nat)`, and types may be omitted when they can be inferred, `forall(x) P(x)`. The Unicode `∀` and `∃` are accepted.

```go
theorem Unbounded() forall(n Nat) exists(m Nat) n < m {
	intro n
	exists n + 1
	omega
}
```

**See also:** [Dependent function type](#dependent-function-type), [exists](#exists-existential).

### Quotient, Quot

The type of the values of `A` up to a relation `r`, where related values become equal.

`Quot(r)` has, for each `a`, an element `Quot.Mk(r, a)`, and the axiom `Quot.Sound` says that `Quot.Mk(r, a) == Quot.Mk(r, b)` when `r(a, b)`. A function on the quotient is a function on `A` that respects `r`: `Quot.Lift(f, h)`, where `h` proves `r(a, b) -> f(a) == f(b)`, and `Quot.Lift(f, h)(Quot.Mk(r, a))` computes to `f(a)`. Quotients build, for example, the integers modulo `n`, or finite sets as lists up to permutation. They are built into the kernel, as in Lean; `Quot.Sound` is also what proves *function extensionality*.

```go
func par(a, b Nat) Prop { a % 2 == b % 2 }

func half(q Quot(par)) Nat {
	Quot.Lift(func(n Nat) { n % 2 }, func(a, b, h) { h }, q)
}

#eval half(Quot.Mk(par, 7)) // 1
```

**See also:** [Axiom](#axiom), [Function extensionality](#function-extensionality-funext).

## R

### Recursor

Another name for an *eliminator*, `T.Rec`.

**See also:** [Eliminator](#eliminator).

### Reduction

One step of *computation*: β, δ, ζ, ι, or η. Repeated, it reaches a *normal form*.

| Rule | Step | Example |
|:---|:---|:---|
| β | apply a function literal | `(func(x) { x + 1 })(2)` ⟶ `2 + 1` |
| δ | unfold a definition | `double(3)` ⟶ `3 + 3` |
| ζ | substitute a `let` | `y := 3; y + y` ⟶ `3 + 3` |
| ι | eliminator on a constructor | `Nat.Rec(z, s, Succ(k))` ⟶ `s(k, Nat.Rec(z, s, k))` |
| η | expand to a literal | `f` ≡ `func(x) { f(x) }` |

The kernel also computes arithmetic on literals, and projects fields of constructors. Here is one term reduced step by step:

```go
func isZero(n Nat) Bool {
	switch n {
	case Zero:    true
	case Succ(_): false
	}
}

#reduce (func(x Nat) { y := x + 1; isZero(y) })(2) // Bool.false
```

![A term reduced step by step, each step labelled by its rule.](figures/term_reduction.svg)

Reduction serves type checking: a type `Vec[A](2 + 1)` is accepted where `Vec[A](3)` is expected because `2 + 1` reduces to `3`. The kernel reduces lazily, only as far as needed to compare two terms, mostly to *whnf*.

**See also:** [β-reduction](#β-reduction), [δ-reduction](#δ-reduction), [ζ-reduction](#ζ-reduction-zeta), [ι-reduction](#ι-reduction-iota), [η (eta)](#η-eta), [whnf](#whnf), [Normal form](#normal-form), [Definitional equality](#definitional-equality).

### Reflection

Proving by computation: a decision procedure written in Goproof is proved correct once, and a goal is then proved by running it on a description of the goal.

A goal like `10 < 20 && 3 != 4` could be proved by lemmas, one comparison at a time. Reflection instead writes a function `check` and proves once and for all that `check(d) == true` implies the proposition that `d` describes. For a particular goal, the tactic builds the description `d`, and the proof is the theorem applied to `Eq.Refl(true)`: the kernel accepts it by computing `check(d)`. `decide` uses the `Decidable` instances as the checking function; `omega` describes its facts as the prelude's `Term`s and checks a *certificate* with `CheckSound`.

**See also:** [decide](#decide), [omega](#omega), [Computation](#computation), [Certificate](#certificate).

### Refinement

In a `switch` or `cases` on a variable, replacing the variable by each case's pattern in the types, so each case knows which value it has (§5.11).

In Go, a `switch` on a value does not change what the cases know about types. In Goproof it does. In a proof of `P(n)`, `cases n` leaves the goals `P(0)` and `P(k + 1)`; in a function whose result type mentions `n`, each case of `switch n` must return the type with `n` replaced. Variables whose types depend on `n`, as a proof `h : n > 0`, are refined with it, and *indices* are solved: the `Cons` case of a `Vec[A](m)` learns `m == n + 1`.

```go
theorem PosPred(n Nat, h n > 0) n - 1 + 1 == n {
	cases n {
	case Zero:    contradiction // h 0 > 0
	case Succ(k): omega         // h k + 1 > 0, target k + 1 - 1 + 1 == k + 1
	}
}
```

**See also:** [Case analysis](#case-analysis), [Pattern](#pattern), [Index](#index).

### revert

A *tactic* that moves hypotheses back into the target: the inverse of `intro`.

`revert x` turns a goal `x T |- P(x)` into `|- forall(x T) P(x)`, with the hypotheses that depend on `x`. It is used before induction, to make the *induction hypothesis* more general; `induction … generalizing` does this for you.

**See also:** [intro](#intro), [generalizing](#generalizing).

### rewrite

A *tactic* that uses an equation `a == b` to replace `a` with `b` in the goal or in a hypothesis.

`rewrite h` finds the first subterm that matches the left side of `h`, filling in the parameters of a lemma, replaces every occurrence of it with the right side, and then tries `rfl`. `rewrite <-h` rewrites from right to left, and `rewrite h at h2` in a hypothesis. Under the hood it builds `Eq.Rec`, the eliminator of equality, with a motive that abstracts the occurrences.

```go
import _ "std/logic"

theorem Rw(a, b Nat, h a == b, h2 a > 0) b > 0 {
	rewrite h at h2
	exact h2
}
```

`rewrite` with an equivalence `p <-> q` needs `Propext`, from `std/logic`.

**See also:** [Propositional equality](#propositional-equality), [simp](#simp), [Congruence](#congruence).

### rfl

"Reflexivity": a *tactic* that closes `a == b` when `a` and `b` are *definitionally equal*; also the fact `a == a`.

`rfl` proves `a == b` by `Eq.Refl`, which the kernel accepts when it can compute `a` and `b` to the same thing. So `rfl` proves `2 + 2 == 4` and `double(3) == 6`, and also `n + 0 == n`, but not `0 + n == n`, which needs induction (*Definitional equality* explains why). It also proves `a <-> a`.

```go
func double(n Nat) Nat { n + n }

theorem D3() double(3) == 6 { rfl }

theorem AddZero(n Nat) n + 0 == n { rfl }
```

**See also:** [Definitional equality](#definitional-equality), [Propositional equality](#propositional-equality).

## S

### simp

A *tactic* that simplifies the goal with a set of rewrite rules, the `@simp` theorems, until nothing changes (§7.8).

`simp` rewrites terms with equations and propositions with equivalences, inside out, using *congruence* to justify each step deep in a term. Its rules are the theorems marked `@simp` in the package, its imports, and the prelude, plus those listed: `simp f, h`. `simp only f, h` uses only the listed ones. It also computes closed arithmetic, decides closed decidable propositions, and simplifies equations between constructors. If the goal becomes `True`, it is closed.

![How simp rewrites a goal.](figures/simp.svg)

```go
func sq(n Nat) Nat { n * n }

@simp
theorem SqZero() sq(0) == 0 { rfl }

theorem UseSq(m Nat) sq(0) + m == m { simp }
```

`simp` never loops on commutativity: a rule that only permutes its arguments applies only when it makes the term smaller in a fixed order.

**See also:** [rewrite](#rewrite), [Congruence](#congruence), [omega](#omega).

### Soundness

The property that only true statements can be proved; above all, that `False` has no proof.

A proof assistant is sound if every theorem it accepts is true. In Goproof, soundness rests on the *kernel*: its type theory is consistent, as Lean's is, and it is implemented correctly. And on the *axioms*: the standard three are consistent together, while a user `axiom` may not be. Everything else, parser, elaborator, tactics, automation, cache, can make correct proofs fail, but cannot make false ones pass. The rules that keep the logic consistent show up as restrictions: no `Type : Type`, *positivity*, *termination*, *elimination from Prop*.

**See also:** [Kernel](#kernel), [Trusted base](#trusted-base), [Axiom](#axiom).

### Sort

The general name of *universes*: `Sort(0)` is `Prop`, `Sort(1)` is `Type`, `Sort(u + 1)` is `Type(u)`.

`Sort(u)` with a level parameter `u` ranges over all universes, `Prop` included, so a definition over `Sort(u)` works for data and for proofs alike. `Type(u)` excludes `Prop`. `Sort(u)` has type `Sort(u + 1)`.

**See also:** [Universe](#universe), [Level](#level).

### sorry

A placeholder for a missing term or proof. The checker accepts it with a warning, and the theorem is not proved.

`sorry` has every type. It lets one sketch a proof top-down, check the overall structure, and fill in the parts later. It is the axiom `SorryAx` in disguise, so `#axioms` reports it, and every theorem that uses a theorem with `sorry` is unproved too.

<!-- errors -->
```go
theorem Later(n Nat) n * 0 == 0 { sorry } // WARNING "sorry"
```

**See also:** [Axiom](#axiom), [Hole](#hole).

### Statement

The proposition a theorem proves: its result type.

In `theorem AddZero(n Nat) n + 0 == n`, the statement is `n + 0 == n`, for all `n`. The statement is what the rest of the world sees of a theorem; its proof is *opaque*. That a statement says what its author means is the one part of a proof that no checker can verify, so statements should be read carefully (*trusted base*).

**See also:** [Theorem](#theorem), [Trusted base](#trusted-base).

### Strict positivity

See [Positivity](#positivity).

### Structural recursion

Recursion where each call is on a part of the argument, as `add(m, k)` inside the case `Succ(k)`. Such recursion always ends, so it needs no proof (§6.9).

This is the usual recursion of functional programming: a function on lists calls itself on the tail, a function on trees on the subtrees. Since every value is built from finitely many constructors, peeling off one at each call must stop. Here is a definition of addition that recurses on its second argument:

```go
func add(m, n Nat) Nat {
	switch n {
	case Zero:    m
	case Succ(k): Succ(add(m, k))
	}
}

theorem AddZero(m Nat) add(m, 0) == m { rfl }

theorem ZeroAdd(n Nat) add(0, n) == n {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): unfold add; rewrite ih
	}
}
```

What happens to it:

1. The `switch` becomes a *case tree*, here a single `Nat.CasesOn`.
2. The checker finds the parameter that every call decreases, `n`, and compiles the function through `Nat.BRecOn`. The call `add(m, k)` becomes a lookup in `Nat.Below`, the table of results for values smaller than `n`. The kernel sees no recursion.
3. The elaborator proves the *equation theorems* `add.Eq1`, `add(m, 0) == m`, and `add.Eq2`, `add(m, k + 1) == Succ(add(m, k))`, used by `unfold add`.

The two theorems show the difference between *definitional* and *propositional equality*. `add(m, 0)` computes to `m`, since the case for `Zero` applies, so `rfl` proves `AddZero`. `add(0, n)` does not compute, since `n` is unknown, so `ZeroAdd` needs induction: in the `Succ` case, `unfold add` turns `add(0, Succ(k))` into `Succ(add(0, k))`, and `ih` rewrites `add(0, k)` to `k`.

A call is structurally smaller if its argument is a variable bound by a constructor pattern of the parameter, at any depth: `case k + 2:` allows calls on `k` and on `k + 1`. When no parameter decreases this way, use *well-founded recursion*.

**See also:** [BRecOn](#brecon), [Below](#below), [Case tree](#case-tree), [Equation theorem](#equation-theorem), [Termination](#termination), [Well-founded recursion](#well-founded-recursion).

### Structure

A `struct`: an inductive type with one *constructor* and no indices, written as in Go (§6.7.3).

A structure's constructor is `T.Mk`, its parameters are the fields, and values are composite literals, `Point{1, 2}` or `Point{x: 1, y: 2}`. Unlike Go's, fields may depend on earlier fields and may hold proofs, so a structure can package data with its invariants. Fields are read by *projection*, and two structures are equal when their fields are (*η*). A structure whose fields have decidable equality gets `==` in `if` and `decide`, as Go's structs are comparable. `And`, `Iff`, and every interface are structures.

```go
type Point struct {
	x, y Int
}

func (p Point) swap() Point { Point{p.y, p.x} }

theorem SwapSwap(p Point) p.swap().swap() == p { rfl }
```

**See also:** [Field](#field), [Projection](#projection), [Embedding](#embedding), [Inductive type](#inductive-type).

### Substitution, subst

Replacing a variable by a term everywhere: from `x == e`, every `x` in the goal becomes `e`.

`rewrite h` replaces occurrences in the target, but `subst h`, when one side of `h` is a variable that the other side does not mention, eliminates the variable altogether: in the target and in every hypothesis, which then no longer mention it (§7.4). The proof is an `Eq.Rec`, as `rewrite`'s.

```go
theorem Sub(a, b Nat, h a == b + 1, ha a < 5) b < 4 {
	subst h // ha becomes b + 1 < 5
	omega
}
```

**See also:** [rewrite](#rewrite), [Propositional equality](#propositional-equality), [Injectivity of constructors, injection](#injectivity-of-constructors-injection).

### Subterm

A part of a term: `x`, `y`, and `x + y` are subterms of `(x + y) * 2`.

Tactics such as `rewrite` and `simp` search the subterms of a goal for matches, and `omega` treats unknown subterms as *atoms*.

**See also:** [Term](#term).

## T

### Tactic

A command in a proof that transforms the *goals*: `intro`, `apply`, `induction`, `simp` (§7).

A theorem's body is a tactic block: a script that builds the *proof term* step by step. Tactics read like the steps of a proof on paper: assume this, split into cases, apply that lemma, compute. Each works on the main *goal* and replaces it by simpler goals; when none is left, the proof is complete. Tactics are written in Go as part of the elaborator, and are not trusted: the kernel checks the term they build. Goproof's tactics:

| Kind | Tactics |
|:---|:---|
| close a goal | `exact`, `rfl`, `assumption`, `contradiction`, `decide`, `omega` |
| work backwards | `apply`, `constructor`, `left`, `right`, `exists`, `exfalso` |
| change the context | `intro`, `revert`, local definitions, destructuring |
| split | `cases`, `induction` |
| rewrite | `rewrite`, `unfold`, `simp`, `show`, `calc` |
| combine | `{ … }`, `try`, `for`, `all`, `auto` |

**See also:** [Goal](#goal), [Proof term](#proof-term), [Proof state](#proof-state).

### Target

The proposition a *goal* must prove, shown after `|-`.

The target of a theorem's first goal is its *statement*. Tactics change it: `intro` takes premises from it, `rewrite` and `simp` rewrite it, `apply` replaces it by the lemma's premises.

**See also:** [Goal](#goal), [Context](#context).

### Term

Any expression of the language: values, types, propositions, and proofs are all terms.

In Go, types and values are different syntactic worlds. In Goproof they are one: `3`, `Nat`, `Type`, `3 == 3`, and `Eq.Refl` are all terms, and each has a type that is itself a term. A function can take a type and return a proposition. The parser has one category, the expression, and the elaborator decides what each one denotes.

**See also:** [Core language](#core-language), [Universe](#universe).

### Termination

The requirement that every function end on every input; without it the logic would be inconsistent.

If Goproof accepted `func f(n Nat) Nat { f(n) + 1 }`, the equation `f(n) == f(n) + 1` would hold, and from it `0 == 1`, and then anything. So every recursive declaration, function or theorem, must be shown to terminate, by *structural recursion* or *well-founded recursion*. The elaborator checks this, and then compiles the recursion into terms the kernel checks without any notion of recursion. A recursive theorem is a proof by induction, and must terminate for the same reason.

<!-- errors -->
```go
func loop(n Nat) Nat { loop(n) } // ERROR "cannot prove termination"
```

Termination is also why Goproof has no loops and no general recursion: a function is a total mathematical function, and can be used in statements.

**See also:** [Structural recursion](#structural-recursion), [Well-founded recursion](#well-founded-recursion), [Soundness](#soundness).

### Theorem

A declaration of a proposition with its proof: `theorem AddZero(n Nat) n + 0 == n { rfl }` (§6.6).

A theorem has a name, parameters, a *statement* after the parameters, and a tactic block as its body. Its parameters are what the statement holds for: `AddZero` states `forall(n Nat) n + 0 == n`, and `AddZero(5)` proves `5 + 0 == 5`. A theorem is used like a function: applied to arguments, it gives a proof of the statement for them. Unlike a function, it is *opaque*: only its statement matters. A theorem may be a method, `n.AddComm(m)`, and may be recursive, which is a proof by induction.

**See also:** [Statement](#statement), [Proof](#proof), [Opaque](#opaque), [Lemma](#lemma).

### True

The proposition with a trivial proof, `True.Intro`.

`True` is an inductive type with one constructor and no fields. Proving it takes nothing, and knowing it gives nothing. `simp` reduces a goal to `True` to close it.

**See also:** [False](#false).

### Trusted base

What one must trust for a proof to be correct: the *kernel*, the *axioms* used, and that the *statement* says what one means (§8.8).

Everything else may have bugs without affecting correctness: the parser, the elaborator, instance resolution, termination checking, the tactics, the cache. They produce terms, and the kernel checks them. `#axioms` lists the axioms a theorem depends on, `sorry` included. The third item is the human part: a correct proof of the wrong statement proves nothing useful. A definition with a subtle bug, or a theorem with a hypothesis that can never hold, passes the checker but does not mean what was intended. The figure under *Elaborator* shows where the boundary lies. An *export* lets a separate verifier, with the kernel alone, check the proof again.

**See also:** [Kernel](#kernel), [Axiom](#axiom), [Soundness](#soundness), [Statement](#statement), [Export](#export).

### Type

The *universe* of ordinary types: `Nat`, `List[Nat]`, `Nat -> Bool` have type `Type`.

`Type` is `Sort(1)`. Types of types are higher up: `Type` itself has type `Type(1)`, and `func(A Type) Type` too. A data type declared without a universe is put in the smallest one that holds its fields, at least `Type`.

**See also:** [Universe](#universe), [Sort](#sort).

### Type class

An `interface` whose implementations, *instances*, are found automatically by *instance resolution*; its members may include laws that every instance must prove (§6.7.4).

A Go interface says which methods a type has. A Goproof interface is a structure, parameterized by a type, whose fields are operations, constants, and *laws*: propositions about the operations. An instance is a value of that structure for a given type, declared explicitly, with proofs of the laws. Generic code takes an instance as an *instance-implicit argument*, and proves things once for every instance:

```go
type Magma[M Type] interface {
	op(a, b M) M
}

type Monoid[M Type] interface {
	Magma[M]
	one M
	opOne(a M) op(a, one) == a
}

instance NatMul Monoid[Nat] {
	Magma: {op: func(a, b) { a * b }},
	one:   1,
	opOne: proof { intro a; show a * 1 == a; omega },
}

var [M Monoid]

theorem OpOne2(a M) op(op(a, one), one) == a {
	rewrite opOne, opOne
}

theorem NatOp() op(2, 3) == 6 { rfl }
```

Here `Monoid` embeds `Magma` and adds a constant and a law. `NatMul` makes `Nat` a monoid under multiplication, proving the law with `omega`. `OpOne2` holds for every monoid, using only the law. In `NatOp`, `op(2, 3)` needs an instance of `Magma[Nat]`, which resolution finds inside `NatMul`, through the embedding; `rfl` then computes `2 * 3`.

Goproof's operators are type classes: `a + b` is `Add.add(a, b)` with an instance of `Add` for the operands' type, and `if` takes a `Decidable` instance. The standard algebraic hierarchy is in `std/algebra`.

**See also:** [Instance](#instance), [Instance resolution](#instance-resolution), [Instance-implicit argument](#instance-implicit-argument), [Embedding](#embedding), [Decidable](#decidable).

### Type theory

The logic of Goproof: everything has a type, propositions are types, and proofs are values.

A type theory is a formal system in which every term has a type, and the typing rules double as rules of logic. Goproof uses the *Calculus of Inductive Constructions*, in the variant of Lean 4: dependent function types, a hierarchy of *universes* with an impredicative `Prop`, *inductive types* with generated *eliminators*, *definitional* η and *proof irrelevance*, and *quotients*. It is a foundation for mathematics as expressive as set theory with a few axioms, and it can compute.

**See also:** [Curry–Howard correspondence](#curryhoward-correspondence), [Kernel](#kernel), [Universe](#universe).

## U

### unfold

A *tactic* that replaces a defined name by its definition (*δ-reduction*).

`unfold double` turns `double(n)` into `n + n`. For a recursive function, it unfolds one step, by its *equation theorems*, and only where the arguments select a case: `unfold add` turns `add(m, Succ(k))` into `Succ(add(m, k))`, but leaves `add(m, k)` alone. Several names are unfolded in order, and `at h` unfolds in a hypothesis.

```go
func double(n Nat) Nat { n + n }

theorem D(n Nat) double(n) == 2 * n {
	unfold double
	omega
}
```

**See also:** [δ-reduction](#δ-reduction), [Equation theorem](#equation-theorem), [simp](#simp).

### Unification

Finding values for unknowns, *metavariables*, that make two terms definitionally equal; how *implicit arguments* are inferred.

To check `List.Cons(1, Nil)`, the elaborator gives `Cons` a metavariable `?A` for its type argument, and must make `Nat`, the type of `1`, equal to `?A`: it assigns `?A := Nat`. In general, unification of `t =?= u` decomposes both terms, compares heads and arguments, unfolds definitions when needed, and assigns a metavariable when one side is a metavariable applied to distinct local variables. Problems it cannot yet solve are postponed until more is known. Unification is part of the elaborator, and its results are checked by the kernel.

**See also:** [Metavariable](#metavariable), [Implicit argument](#implicit-argument), [Definitional equality](#definitional-equality).

### Universe

A type whose values are types: `Type` contains `Nat`; `Type(1)` contains `Type`; and so on. `Prop` is the universe of propositions (§5.2).

Every term has a type, so types must have types too. If `Type` had type `Type`, the logic would be inconsistent (Girard's paradox, a typed form of Russell's), so the universes form a hierarchy: `Prop : Type : Type(1) : Type(2) : …`, written uniformly `Sort(0) : Sort(1) : Sort(2) : …`. A type that quantifies over a universe lives one level higher. Universes are not cumulative: `Nat : Type` does not make `Nat : Type(1)`; `ULift` moves a type up when needed.

![The universes. Each is a term of the next; Prop is impredicative.](figures/universes.svg)

**See also:** [Level](#level), [Sort](#sort), [Prop](#prop), [Universe polymorphism](#universe-polymorphism), [Impredicative](#impredicative).

### Universe polymorphism

A declaration that works in every universe, through a *level parameter*: `func id[u Level, A Sort(u)](x A) A`.

Without it, `List` would have to be declared once for types in `Type`, once more for `Type(1)`, and so on. A level parameter makes one declaration serve all levels. The levels are inferred at each use, so users rarely write them.

```go
func id[u Level, A Sort(u)](x A) A { x }

#check id(3)             // id(3) : Nat
#check id(Nat)           // id(Nat) : Type
#check id(Eq.Refl[_, 1]) // id(Eq.Refl) : 1 == 1
```

**See also:** [Level](#level), [Universe](#universe).

## V

### Variable (var)

At package level, a parameter shared by the declarations that follow, so that related theorems need not repeat it: `var [A Type]` (§6.4).

A `var` declares a name and a type, not a storage location: Goproof has no mutable state. Each later declaration in the file that mentions the variable in its signature gets it as a leading parameter. It plays the role of Lean's `variable`, and the opposite role of an *auto-bound implicit*: names are declared once, explicitly.

```go
import "std/list"

var [A Type]
var xs, ys List[A]

theorem AppendNil() xs.Append(Nil) == xs {
	induction xs {
	case Nil:            rfl
	case Cons(x, t, ih): unfold List.Append; rewrite ih
	}
}
```

`AppendNil` is `AppendNil[A Type](xs List[A])`: it mentions `xs`, whose type mentions `A`, and does not mention `ys`.

**See also:** [Implicit argument](#implicit-argument), [Auto-bound implicit](#auto-bound-implicit), [Parameter](#parameter).

## W

### Well-founded recursion

Recursion justified by a *measure* that decreases at each call, as `gcd(b, a % b)` with `a % b < b`. Declared with `decreasing` (§6.9).

Euclid's algorithm calls itself on `a % b`, which is not a part of `b` in the sense of *structural recursion*. It ends because the second argument gets smaller each time, and natural numbers cannot decrease forever:

```go
func gcd(a, b Nat) Nat decreasing b {
	if h := b == 0 { a } else { gcd(b, a%b) }
}

#eval gcd(48, 18) // 6
```

![Well-founded recursion: the measure decreases at every call.](figures/term_wf.svg)

The clause `decreasing b` names the measure. At the call `gcd(b, a%b)`, the checker must prove that the new measure is smaller, `a % b < b`. It may use what is known at the call: `h : !(b == 0)` from the `if`. The default proof, ending with `omega`, finds this.

The function compiles to `WellFounded.Fix`, recursion on a proof of *accessibility* (`Acc`) for `<` on `Nat`. This is why the proof of the obligation is part of the term: each call carries the proof that its argument is smaller. And it is why such functions compute: the kernel unfolds the prelude's proof that `<` is well-founded, which uses no axioms, to reduce `Acc.Rec`. The *equation theorems* are proved by `WellFounded.FixEq`.

**See also:** [Measure](#measure), [decreasing](#decreasing), [Acc](#acc-accessibility), [Well-founded relation](#well-founded-relation), [Termination](#termination), [Structural recursion](#structural-recursion).

### Well-founded relation

An order with no infinite descending chain, as `<` on `Nat`.

A relation `r` is well-founded, `WellFounded[A, r]`, if every value is *accessible* (`Acc`): every chain `… r x2 r x1 r x0` is finite. `<` on `Nat` is; `<` on `Int` is not, since `0 > -1 > -2 > …`. New well-founded relations come from old: the inverse image under a function (`InvImage`, which is how a *measure* works) and the lexicographic order on pairs (`Lex`). A type with an instance of `WellFoundedRelation` may be used as a measure.

**See also:** [Acc](#acc-accessibility), [Well-founded recursion](#well-founded-recursion), [Measure](#measure).

### whnf

"Weak head normal form": a term reduced until its outermost part is a constructor, a function literal, a type, or stuck.

To decide whether `f(a)` and `Succ(b)` are equal, the kernel need not compute everything: reducing `f(a)` until its head is known often suffices. If the head is `Zero`, they differ; if it is `Succ(c)`, it remains to compare `c` and `b`. A term is in whnf when no reduction applies at its head: `Succ(2 + 2)` is in whnf, though not in *normal form*. A term is stuck when its head is a variable or an axiom, as `Nat.Rec(z, s, n)` for a variable `n`. Computing the whnf is the kernel's main step of computation (Kernel.md §4.2).

**See also:** [Reduction](#reduction), [Normal form](#normal-form), [Definitional equality](#definitional-equality).

### Witness

The value that proves an existential: in `exists 2` for `exists(n Nat) n + n == 4`, the witness is `2`.

A constructive proof of `exists(x A) P(x)` contains a witness `w` and a proof of `P(w)`. The tactic `exists w` gives the witness and leaves `P(w)` to prove; `{w, h}` gives both. When an existential is a hypothesis, destructuring it names its witness: `n, hn := h`.

**See also:** [exists](#exists-existential), [Dependent pair](#dependent-pair).

## Z

### ζ-reduction (zeta)

Replacing a `let`-bound name by its value.

`y := 3; y + y` reduces to `3 + 3`. ζ (zeta) is what keeps a local definition transparent to the type checker: a proof about `y` may use that `y` is `3`. The kernel also applies it to let-bound locals in the context.

**See also:** [Let](#let), [Reduction](#reduction).
