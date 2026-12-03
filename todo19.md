# M19: Forward reasoning — tasks

M19 makes an axiomatic development as short as its Lean original. Euclid I.1 in `examples/euclid/book1/prop01.gp` takes about 30 lines today; the Lean proof of Elements-of-Euclid takes 6, through `euclid_apply` and `euclid_finish`. After M19:

```go
theorem Proposition1(a, b Point, AB Line, h DistinctPointsOnLine(a, b, AB)) ∃(c Point) Len(c, a) == Len(a, b) ∧ Len(c, b) == Len(a, b) ∧ ¬c.OnLine(AB) {
	BCD, ... := CircleFromPoints(a, b, ...)
	ACE, ... := CircleFromPoints(b, a, ...)
	c, ... := IntersectionCircles(BCD, ACE, ...)
	exists c
	saturate
}
```

The length came from four sources:

- **Hypotheses passed by hand.** Every hypothesis of an axiom is an argument, and every part of a result is named.
- **Consequences stated by hand.** Facts that follow from the rules are written out: that the circles meet, the symmetries of lengths, and the radii.
- **A hand proof of `!c.OnLine(AB)`.** It refutes `c == a` and `c == b`, shows that `Len(a, b)` is positive, and takes the three cases of `BetweenPoints`.
- **Small frictions:**
  - `b != a` from `a != b`;
  - a numeral that defaults to `Nat` too early;
  - no methods on axiomatized sorts.

None of this is specific to geometry. Forward chaining over Horn rules, with arithmetic, is the forward half of the roadmap's "rule-based search in the style of Aesop".

Design decisions, in the spec from the task that introduces each:

- **`...` in a call** (§5), as the last argument: `f(a, b, ...)`.
  - The remaining explicit parameters become holes, as `_` does.
  - After the application unifies, each hole whose type is a proposition is proved by `saturate` in the current context.
  - Any other hole must be determined by unification, or it is an error at the `...`.
  - In a term outside a tactic, the holes are proved by hypotheses only.
  - `...` is already a token (§4.6).
- **`...` in destructuring** (§7.3), as the last name: `BCD, ... := e`.
  - The first components are named.
  - The rest go into the context as hypotheses, with `&&` and `exists` taken apart all the way.
  - Their names are fresh and shown in the goals (`h1`, `h2`, …, the first free ones). No hypothesis is inaccessible.
- **`@forward`** (§6.10) marks a theorem or axiom as a rule of `saturate`. Its statement is `forall xs, P1 -> … -> Pn -> C`.
  - `C` is an atom, a negated atom, an equation, a comparison, or `&&` or `||` of these.
  - A conclusion `exists` is an error at the attribute: constructions stay explicit, as in System E.
  - The rules of a package are its own and those of the packages it imports, directly or not, carried in views as `@auto` hints are.
- **`saturate`** (§7.8): `saturate`, `saturate R1, R2`, `saturate(depth: n)`.
  - **Facts.** The hypotheses, with definitions unfolded to `&&` or `exists` and taken apart.
  - **Matching.** The rules and the listed lemmas fire to a fixpoint. Premises are matched first-order against the facts. A variable that no premise determines ranges over the locals of its type.
  - **Premises,** by kind:
    - an atom or a negated atom: a fact;
    - `x == y`: `rfl` or a fact;
    - `x != y`: a fact in either order, or a refutation of `x == y`, by substitution and a nested, bounded `saturate`;
    - a comparison over a `LinearOrderedField`: `linarith` over the facts.
  - **Disjunctions** among the conclusions split the goal into cases, to a bounded depth.
  - **Goals:**
    - `&&` is split;
    - `!P` introduces `P`;
    - `False` comes from `P` and `!P`, or from `linarith`;
    - an atom must be a fact;
    - a comparison goes to `linarith`;
    - an `exists` is not handled.
  - **Proofs.** Every fact keeps its derivation, and the proof is a term that the kernel checks.
  - **Bounds.** Rounds, facts, instantiations, and split depth all have caps. `depth:` scales them. The interrupt of `limit.Guard` applies.
  - **Diagnostics.** With `-v`, the notes show the rules fired. On failure, the message lists the facts reached that bear on the goal.
- **Receivers on axiomatized sorts** (§6.5, §6.6).
  - A receiver may name an axiom of the package whose type is a sort, as `axiom Point() Type`.
  - `axiom` takes a receiver, as `theorem` does: `axiom (p Point) OnLine(L Line) Prop`.

Do the tasks in order. Each one ends with something tested.

## Tasks

**T1. Small fixes.**
- A prelude lemma `NeSymm` for `!=`. `auto` accepts `b != a` and `b == a` for `a != b` and `a == b`.
- A numeral argument, as in `LtOfLeNe(0, Len(a, b), …)`, takes its type from the later arguments instead of defaulting to `Nat` first.
- Tests go in `elab/testdata`.

**T2. Receivers on axiomatized sorts.**
- `bindMethod` and the lookup of `x.f` by the head constant of `x`'s type (`elab/methods.go`).
- The receiver of `AxiomDecl` in the parser, the formatter, `doc/ast.asdl`, `doc/grammar.asdl`, and the spec.
- An error file for a receiver that is not a sort.

**T3. `...` in calls and destructuring.**
- The parser, the AST, the formatter, golden tests, and the spec.
- In the elaborator, the holes of the call and the fresh names of the destructuring.
- Until T4, the holes are proved by hypotheses, up to the symmetry of `==` and `!=`.
- An error file for an undetermined hole that is not a proof.

**T4. `@forward` and `saturate`** (`elab/tactic_saturate.go`).
- The attribute and its check, and the rules in views.
- The engine: facts, matching, premises by kind, case splits, goals, derivations, bounds, and notes.
- `linarith` reused as a function over a list of facts.
- `...` holes proved by `saturate`.
- `elab/testdata/saturate.gp` with its `.out`, covering:
  - Horn chains;
  - free variables;
  - case splits;
  - `!=` by refutation;
  - arithmetic premises;
  - the bounds hit.
- Error files for `@forward` with an `exists` conclusion, and for a failing `saturate`.
- `FuzzCheck` for 3m, with limits.

**T5. Euclid, rewritten.**
- In `examples/euclid/systeme`:
  - the relations become methods;
  - the inference rules are marked `@forward`;
  - add the lemma `LenPos(a, b, h a != b) 0 < Len(a, b)`.
- I.1 and I.1′ in `book1` as above.
- The README's gaps, updated.
- `#axioms` unchanged, except for `LenPos`.

**T6. Review.**
- `doc/Tactics.md` and `doc/Elaborator.md`.
- The VS Code grammar (`syntax.TacticNames`, `grammar_test.go`).
- `CLAUDE.md`, and `Roadmap.md` (the Aesop item narrowed to backward rules).
- `make lint test check verify`, and `make bench` against `main`.

**Done when** I.1 and I.1′ are proved as above, `saturate` and `...` are specified and tested, and the checks of CI pass with no regression of the benchmarks.
