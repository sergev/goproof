# M1: Spec and examples — tasks

M1 produces `doc/spec.md` (grammar and informal semantics) and a set of example `.gp` files. Later milestones use the examples as acceptance tests. No Go code is written in M1.

Do the tasks in order. Each one ends with something written down.

## T1. Lexical structure
- [x] Choose the character set: UTF-8 source, ASCII required, and decide which Unicode characters are allowed in identifiers (`α`, `h'`, subscripts?).
- [x] Take Go's keywords as the base, and add the new ones: `inductive`, `theorem`, `proof`, `forall`, `exists`, `axiom`, `instance`, `Prop`, `Type`, `Sort`, and others as needed.
- [x] Decide on comments (Go's `//` and `/* */`) and on doc comments.
- [x] Define operators and punctuation: `==`, `!=`, `<=`, `&&`, `||`, `!`, `->`, `:=`, `:`, and so on. Decide whether there are Unicode aliases (`→`, `∀`, `≤`).
- [x] Specify the semicolon insertion rule, taken from Go's rule and adjusted for the new tokens.
- [x] Define literals: natural numbers, strings, chars.
- Done when: `doc/spec.md` has a complete Lexical section with token EBNF.

## T2. Terms and types
- [x] Application: Go-style `f(x, y)`. Decide how partial application and currying work.
- [x] Pi types: `func(x A) B`, with an arrow form when the type is not dependent. Lambdas as func literals: decide between `func(x A) B { ... }` and a shorter form.
- [x] Implicit arguments: `[T Type]` when declaring, `f[Nat](x)` to pass them explicitly, and auto-bound implicits.
- [x] Universes: `Prop`, `Type`, `Type(n)`, `Sort(u)`, and universe parameters on declarations.
- [x] Decide whether function bodies are expressions or statements with `return`. Define local `x := e` and `let`.
- [x] `switch` expressions for pattern matching, including nested patterns, wildcards, and match over several values at once.
- [x] Logical notation: `==` meaning `Eq`, `&&`/`||`/`!` meaning And/Or/Not, `forall`/`exists`, and `<->` or an `iff` form.
- [x] Anonymous constructors and struct literals, and field access `x.f`.
- Done when: the expression grammar is in EBNF, with a precedence table.

## T3. Declarations
- [x] `package` and `import`, and how names resolve: qualified `nat.add`, and exported names capitalized like Go's (or not).
- [x] Define `func`, `theorem` (its result must be in `Prop`), and `axiom`.
- [x] `type T inductive { ... }`: parameters versus indices, constructors whose result types are indices, and mutual inductive types.
- [x] `struct`: fields, dependent fields, and `extends`.
- [x] `interface` as a type class, and the `instance` declaration. Decide whether instances are explicit, unlike Go's implicit satisfaction.
- [x] Package-level `var` declarations: variables added automatically as parameters, replacing auto-bound implicits (§6.4).
- [x] Recursion: structural recursion is the default. Write well-founded recursion with a `decreasing` clause. Write mutual recursion.
- Done when: the declaration grammar is in EBNF.

## T4. Tactic language
- [x] Use `proof { ... }` as the body of a theorem and as an expression inside terms.
- [x] Sequence tactics by newline or `;`, and write case blocks for `induction`/`cases` (`case succ(k, ih):`).
- [x] Specify the syntax and meaning of each M7 tactic: `intro`, `exact`, `apply`, `rfl`, `rewrite`, `cases`, `induction`, `have`, `show`, `calc`, `constructor`, `exists`, `contradiction`, `sorry`, plus `simp [...]` for later.
- [x] Choose the syntax for focusing on goals and for combinators (`first`, `repeat`, `try`, `<;>` or a Go-like equivalent).
- Done when: the spec has a Tactics section listing each tactic's syntax, effect on the goal, and failure cases.

## T5. Semantics
- [x] Give each surface construct's meaning in core terms: Pi, Sort, Const, inductive declarations and recursors, projections.
- [x] Specify the typing rules informally: universe levels (`imax` for Prop), proof irrelevance, and the strict positivity requirement.
- [x] State the axioms: `propext`, `Quot.sound`, `Classical.choice`, and when each may be used.
- [x] Specify name resolution, the package and namespace model, and visibility.
- Done when: the spec has a Semantics section that relates each construct to M2's kernel.

## T6. Example files (`examples/`)
- [x] `logic.gp`: And, Or, Not, Iff, Exists, and basic proofs of each.
- [x] `eq.gp`: Eq, symmetry, transitivity, congruence, and rewriting.
- [x] `bool.gp`: Bool, decidable equality, and a small `decide`-style proof.
- [x] `nat.gp`: Nat, add, mul, plus commutativity and associativity proved by induction.
- [x] `list.gp`: List, append, length, reverse, and `length(append(xs, ys))`.
- [x] `vec.gp`: Vec as an inductive family, safe `head`, and `append` with the length in the type.
- [x] `monoid.gp`: a `Monoid` interface, instances for Nat, and a generic lemma.
- [x] `parity.gp`: mutual `even`/`odd` and a proof about them.
- [x] `gcd.gp`: gcd by well-founded recursion with a `decreasing` clause, and one lemma about it.
- [x] `tactics.gp`: an example of every M7 tactic, including `calc`, `have`, and `show`.
- Done when: every construct in the spec appears in at least one example.

## T7. Negative examples (`examples/errors/`)
- [x] Choose the expected-error convention: a Go-style `// ERROR "regexp"` comment on the offending line.
- [x] Write files the checker must reject:
  - a non-positive inductive type;
  - a universe inconsistency (`Type : Type`);
  - non-terminating recursion;
  - a wrong proof;
  - an incomplete `switch`;
  - an unresolved implicit argument;
  - a use of `sorry` where it is forbidden.
- [x] Use GCC style for error messages. (spec Appendix B)
- [x] Colorize error messages when stderr is a tty. (spec Appendix B)
- Done when: each M2–M7 rejection rule has at least one file.

## T8. Consistency review
- [ ] Read each example against the EBNF and confirm it parses by hand. Fix whichever is wrong, the spec or the example.
- [ ] Check every proof by hand for mathematical correctness, step by step.
- [ ] Translate a few examples to Lean 4 and check them there, to confirm the proofs and the core encoding.
- [ ] Record the remaining open questions in an "Open questions" section of the spec.
- [ ] Update the README example and the Roadmap.md syntax sketch to match the final spec.
- Done when: the spec, the examples, the README, and the Roadmap all agree.
