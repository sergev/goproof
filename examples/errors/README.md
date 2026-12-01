# Negative examples

The files in this directory are programs the checker must reject or warn about. The convention follows the Go compiler's `test` directory:

- **Standalone files.** Each file is checked on its own, as a single-file package. The files do not form one package, unlike `examples/`.
- **Marker.** The first line is `// errorcheck`.
- **Expected diagnostics.** A line where the checker must report an error ends with `// ERROR "regexp"`. A line where it must report a warning ends with `// WARNING "regexp"`.
- **Matching.** The checker must report a diagnostic matching the regexp on each marked line, and no other diagnostics. Several alternatives can be written in one regexp with `|`.
- **Recovery.** After a lexical or syntax error, the checker skips to the next top-level declaration (spec, Appendix B). So each such case is in a declaration of its own.
- **What is matched.** The regexp is matched against the message text of the GCC-style diagnostic, after `error: ` or `warning: ` (spec, Appendix B). Colors are off when the tests run.

The regexps are deliberately loose, because the wording of messages is not fixed yet. Tighten them as each milestone fixes its messages.

**Running.** The harness is `TestErrorCheck` in [cmd/goproof/errorcheck_test.go](../../cmd/goproof/errorcheck_test.go). It runs only the files whose milestones are done, listed there: so far `lexical.gp` and `syntax.gp`. The other files must parse without syntax errors, which `syntax` tests check. The files here are formatted with `goproof fmt`, except `lexical.gp` and `syntax.gp`, which have syntax errors.

## Coverage

Most rejection rules of the spec ([doc/spec.md](../../doc/spec.md)) have a case. Each case is marked with its section in the file.

| File | Rules | Milestone |
|---|---|---|
| [lexical.gp](lexical.gp) | letters outside the allowed scripts, letter after a prime, reserved and unknown characters, legacy octal, floating-point literals | M3 |
| [lookalike.gp](lookalike.gp) | warnings for mixed scripts (M3) and confusable identifiers (M5, comparing the skeletons of `syntax.Skeleton` across the package) | M3, M5 |
| [syntax.gp](syntax.gp) | keyword as identifier, chained comparisons, `if` without `else`, mixed named and unnamed parameters, mixed positional and keyed bracket arguments, `goto`, `fallthrough`, brace on the next line | M3 |
| [names.gp](names.gp) | unused import, auto-bound implicit, unqualified constructor without expected type, redeclaration, shadowed variable, variable used only in a body, unknown or misplaced attribute | M4, M5 |
| [implicit.gp](implicit.gp) | implicit argument that cannot be inferred, unsolved hole, undetermined universe level | M5 |
| [types.gp](types.gp) | wrong proof term, `func` returning a proof, `theorem` with a non-proposition statement, logical operator on a non-proposition, conversion without coercion or with two arguments, destructuring a type with several constructors, undecidable `if` condition | M4 |
| [universe.gp](universe.gp) | `Type : Type`, field in a larger universe | M2 |
| [inductive.gp](inductive.gp) | non-positive occurrence, nested occurrence, missing constructor result type, mutual types with different parameters, cycle mixing types and functions | M2, M6 |
| [elim.gp](elim.gp) | eliminating a proof of `exists` or `\|\|` into data | M2 |
| [termination.gp](termination.gp) | non-decreasing recursion, recursion on a larger value, false `decreasing` obligation, self-proving theorem | M6 |
| [switch.gp](switch.gp) | incomplete `switch`, alternatives binding different names, pattern count | M6 |
| [tactics.gp](tactics.gp) | unsolved goals, no goals, failing `rfl`, `rewrite`, `apply`, `intro`, `show`, `exists`, `left`, `unfold`, `revert`, `contradiction`, missing and impossible `case` clauses, `induction` on a non-inductive type, wrong `calc` step | M7 |
| [instances.gp](instances.gp) | overlapping instances, instance of a non-interface, clashing interface members, clashing embedded fields | M10 |
| [sorry.gp](sorry.gp) | warning for `sorry` in tactics and terms | M7 |

Not covered yet:
- **Several packages needed:** access to an unexported name of another package (§6.3), an import cycle (§6.1), and an ambiguous method selector (§6.5);
- **File-level problems:** a byte order mark after the start of the file (§3);
- **Recursion rules:** a recursive group containing an axiom or an instance (§6.2), and mutual `decreasing` measures of different types (§6.9).
