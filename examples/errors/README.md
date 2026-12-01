# Negative examples

The files in this directory are programs the checker must reject or warn about. The convention follows the Go compiler's `test` directory:

- **Standalone files.** Each file is checked on its own, as a single-file package. The files do not form one package, unlike `examples/`.
- **Marker.** The first line is `// errorcheck`.
- **Expected diagnostics.** A line where the checker must report an error ends with `// ERROR "regexp"`. A line where it must report a warning ends with `// WARNING "regexp"`.
- **Matching.** The checker must report a diagnostic matching the regexp on each marked line, and no other diagnostics. Several alternatives can be written in one regexp with `|`.
- **What is matched.** The regexp is matched against the message text of the GCC-style diagnostic, after `error: ` or `warning: ` (spec, Appendix B). Colors are off when the tests run.

The regexps are deliberately loose, because the wording of messages is not fixed yet. Tighten them once the checker exists.

## Coverage

Every rejection rule of the spec ([doc/spec.md](../../doc/spec.md)) has at least one case. Each is marked with its section in the file.

| File | Rules | Milestone |
|---|---|---|
| [lexical.gp](lexical.gp) | letters outside the allowed scripts, letter after a prime, reserved and unknown characters, legacy octal, floating-point literals | M3 |
| [lookalike.gp](lookalike.gp) | warnings for mixed scripts and confusable identifiers | M3, M5 |
| [syntax.gp](syntax.gp) | chained comparisons, `if` without `else`, mixed named and unnamed parameters, mixed positional and keyed bracket arguments, `goto`, `fallthrough`, brace on the next line | M3 |
| [names.gp](names.gp) | unused import, auto-bound implicit, unqualified constructor without expected type, redeclaration, shadowed variable, variable used only in a body, unknown attribute | M4, M5 |
| [implicit.gp](implicit.gp) | implicit argument that cannot be inferred, unsolved hole, undetermined universe level | M5 |
| [types.gp](types.gp) | wrong proof term, `func` returning a proof, `theorem` with a non-proposition statement, logical operator on a non-proposition, conversion without coercion | M4 |
| [universe.gp](universe.gp) | `Type : Type`, field in a larger universe | M2 |
| [inductive.gp](inductive.gp) | non-positive occurrence, nested occurrence, missing constructor result type, mutual types with different parameters, cycle mixing types and functions | M2, M6 |
| [elim.gp](elim.gp) | eliminating a proof of `exists` or `\|\|` into data | M2 |
| [termination.gp](termination.gp) | non-decreasing recursion, recursion on a larger value, false `decreasing` obligation, self-proving theorem | M6 |
| [switch.gp](switch.gp) | incomplete `switch`, alternatives binding different names, pattern count | M6 |
| [tactics.gp](tactics.gp) | unsolved goals, no goals, failing `rfl`, `rewrite`, `apply`, `intro`, `show`, `contradiction`, missing and impossible `case` clauses, `induction` on a non-inductive type, wrong `calc` step | M7 |
| [instances.gp](instances.gp) | overlapping instances, instance of a non-interface, clashing interface members, clashing embedded fields | M10 |
| [sorry.gp](sorry.gp) | warning for `sorry` in tactics and terms | M7 |

Not covered: access to an unexported name of another package (§6.3), because it needs two packages.
