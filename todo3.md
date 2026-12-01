# M3: Frontend — tasks

M3 builds the frontend: source positions and diagnostics, the lexer, the AST, the parser, and the formatter. It covers the whole surface syntax of [doc/spec.md](doc/spec.md) §3–§7: terms, declarations, and tactic blocks. Nothing is elaborated yet. The output is an AST that the elaborator (M4) will consume, and source text that the formatter prints back.

The packages are `syntax/` (positions, tokens, lexer, AST, parser), `diag/` (diagnostics), and `format/` (the formatter). None of them is trusted. Do the tasks in order. Each one ends with something tested.

## T1. Source files and positions
- [ ] Create the package `syntax/`, with a compact position type, a file set that maps positions to file, line, and column, and line tables for excerpts.
- [ ] Count columns in Unicode code points, as Appendix B requires.
- [ ] Read source files as UTF-8: reject invalid UTF-8, ignore a byte order mark at the start, and reject one anywhere else (spec §3).
- Done when: positions round-trip to line and column in unit tests, including multi-byte characters and a leading BOM.

## T2. Diagnostics
- [ ] Create the package `diag/`, for errors, warnings, and notes in the GCC style of spec Appendix B: the header line, the source excerpt with a caret, and `note:` lines.
- [ ] Sort diagnostics in source order, with files in order of their names.
- [ ] Colorize when standard error is a terminal, with GCC's colors. Support `-color=auto|always|never` and `NO_COLOR`. Detect a terminal with the standard library only.
- [ ] Count errors, so the CLI can set its exit status.
- Done when: golden tests show the exact output, with and without colors.

## T3. Tokens and the lexer core
- [ ] Define the token kinds: identifiers, keywords (spec §4.5), operators and punctuation (§4.6), literals, directives, attributes, and semicolons.
- [ ] Lex by longest match, including `...`, `<->`, `<-`, `->`, and `:=`.
- [ ] Map the Unicode aliases of §4.6 (`→`, `∀`, `≤`, and the others) to the same tokens as their ASCII forms. Keep the source spelling only for positions.
- [ ] Skip comments, and keep them, with positions, for doc comments and the formatter (§4.1). A general comment with no newline acts as a space; any other comment acts as a newline.
- [ ] Insert semicolons by the rule of §4.3.
- Done when: table tests cover every operator, every alias, comments, and semicolon insertion, including after `sorry`, `Prop`, `)`, and an attribute.

## T4. Identifiers
- [ ] Implement the letter rule of spec §3.1:
  - letters of the Latin, Greek, and Cyrillic scripts (categories Lu, Ll, Lt, Lo);
  - letters of the Letterlike Symbols block;
  - the Mathematical Alphanumeric Symbols block, including its digits;
  - without modifier letters, `ª` and `º`, fullwidth Latin, and the Ohm, Kelvin, and Angstrom signs.

  Use the standard `unicode` package's script and category tables.
- [ ] Lex subscripts after the first character, and trailing primes (§4.4).
- [ ] Report a letter, digit, or subscript directly after a prime as an error.
- [ ] Tell a prime from the start of a character literal by the preceding character (§4.4, §4.8).
- [ ] Report other characters, and the reserved `?`, `$`, and `\`, as "invalid character" (§4.6).
- Done when: the cases of §4.4 lex as specified, and the identifier and character cases of `examples/errors/lexical.gp` are reported.

## T5. Literals, directives, and attributes
- [ ] Lex integer literals with Go's syntax: base prefixes and underscores, and values of any size (§4.7). Report legacy octal (`0755`) and floating-point text (`1.5`, `1e9`) as errors.
- [ ] Lex character literals and interpreted strings with Go's escapes, and raw strings without carriage returns (§4.8, §4.9). Store the decoded values.
- [ ] Lex `#name` as a directive and `@name` as an attribute (§4.10, §4.11). Reject `#` and `@` anywhere else.
- Done when: table tests cover every literal form and escape, and the literal cases of `examples/errors/lexical.gp` are reported.

## T6. Look-alike letters
- [ ] Warn when an identifier mixes Cyrillic with Latin or Greek letters (spec §4.4.1, rule 1).
- [ ] Generate a skeleton table from the Unicode `confusables.txt` (UTS #39) with a `go generate` program, and commit the generated table. Implement the skeleton function for rule 2.
- The comparison of skeletons across a package (rule 2) needs name resolution. It belongs to M5 and uses this function.
- Done when: `x` and `𝐱` have the same skeleton, `cop` and `сор` do too, and the mixed-script case of `examples/errors/lookalike.gp` is reported.

## T7. AST
- [ ] Define the AST nodes for every production of spec §5, §6, and §7, following the abstract grammar in [doc/grammar.asdl](doc/grammar.asdl):
  - **Terms:** universes and levels, function types, quantifiers, function literals, applications with bracket and parenthesized arguments, composite literals, blocks, `if`, `switch` with patterns, `proof`, and `sorry`.
  - **Declarations:** the package clause, imports, `var`, `func`, `theorem`, `axiom`, types (alias, inductive, struct, interface), `instance`, attributes, and directives.
  - **Tactics:** every tactic of §7.9, with case clauses, `calc` steps, and the combinators.
- [ ] Give every node its position and end position. Attach doc comments to declarations.
- [ ] Write a debug dump of the AST, for parser tests.
- Done when: the package compiles, and nodes can be built and dumped in tests.

## T8. Parser: terms
- [ ] Write a hand-written recursive descent parser with the operator table of spec §5.7:
  - `^` is right-associative and takes a signed right operand;
  - comparisons do not associate;
  - `&&`, `||`, and `->` are right-associative;
  - `<->` binds loosest.
- [ ] Parse universes and levels (§5.2).
- [ ] Parse function types and signatures (§5.3):
  - parameter lists that are all named or all unnamed;
  - bracket parameters with their shorthand;
  - result types that extend as far right as possible.
- [ ] Parse quantifiers, function literals, and composite literals (§5.4, §5.5, §5.9).
- [ ] Parse the two argument forms (§5.6): bracket arguments, either all positional or all keyed, and parenthesized arguments.
- [ ] Implement header contexts (§5.12): at the outermost level, `{` ends the expression, and `func(…) R` is a type.
- Done when: AST dump tests cover precedence, associativity, and header contexts, and the term cases of `examples/errors/syntax.gp` are reported.

## T9. Parser: blocks and control
- [ ] Parse blocks with local definitions (§5.10): `x := e`, `var x T = e`, several names at once, destructuring, and a final value expression.
- [ ] Parse `if` with `else` required, including `if h := c` (§5.11).
- [ ] Parse `switch` with several scrutinees, patterns, alternatives, and `default`.
- [ ] Reject `goto`, `fallthrough`, and the other Go keywords that have no meaning (§4.5).
- [ ] Parse `proof { … }` and `sorry` (§5.13).
- Done when: the examples' function bodies parse, and the `if`, `goto`, and `fallthrough` cases of `examples/errors/syntax.gp` are reported.

## T10. Parser: declarations
- [ ] Parse source files (§6.1, §6.12): the package clause, imports, and top-level declarations in any order.
- [ ] Parse `var` declarations (§6.4), and `func` and `theorem` with receivers and `decreasing` clauses (§6.5, §6.6, §6.9). Parse `axiom` declarations.
- [ ] Parse type declarations (§6.7):
  - aliases;
  - inductive types with indices and constructor result types;
  - structs with embedded fields;
  - interfaces.
- [ ] Parse instances (§6.8), attributes with arguments (§6.10), and directives (§6.11).
- Done when: every file in `examples/` parses, and the declaration cases of `examples/errors/syntax.gp` are reported, including the brace on the next line.

## T11. Parser: tactics
- [ ] Parse tactic blocks (§7.2). Recognize tactic names and the words `at`, `generalizing`, and `only` by position, not as keywords. A line `names := e` is always a local definition.
- [ ] Parse every tactic of §7.4, `cases` and `induction` with their case clauses (§7.5), and `calc` with `_` steps (§7.6).
- [ ] Parse the combinators of §7.7: focus blocks, `try … else`, `for`, and `all`.
- Done when: every proof in `examples/` parses, and `examples/errors/tactics.gp` parses without syntax errors (its errors belong to M7).

## T12. Syntax error recovery
- [ ] After a lexical or syntax error, skip to the next top-level declaration, so each declaration reports at most one such error (Appendix B).
- [ ] Phrase messages as Go does ("unexpected X, expected Y"), positioned at the offending token.
- [ ] Make the parser total: it never panics and always terminates, on any input.
- Done when: `examples/errors/lexical.gp` and `examples/errors/syntax.gp` produce exactly their expected diagnostics, and every other file in `examples/errors/` parses cleanly.

## T13. Formatter
- [ ] Create the package `format/`, which prints an AST as source text in a single canonical style, in the manner of `gofmt`:
  - tabs for indentation;
  - alignment of case clauses, fields, and trailing comments with `text/tabwriter`;
  - Go's spacing around binary operators by precedence.
- [ ] Rewrite the Unicode aliases to ASCII (§4.6).
- [ ] Insert only the parentheses the grammar needs, and keep those the author wrote.
- [ ] Keep all comments in place, including doc comments and trailing comments.
- [ ] Preserve blank lines between declarations and statements, collapsing runs of them to one, as `gofmt` does.
- Done when: every file in `examples/` formats without losing a comment, and formatting is idempotent.

## T14. Golden tests and fuzzing
- [ ] Add golden tests over `syntax/testdata/*.gp` and `format/testdata/*.gp`:
  - the AST dump matches a `.golden` file;
  - the formatted output matches a `.golden` file;
  - parsing the formatted output gives the same AST, ignoring positions;
  - formatting it again changes nothing.
- [ ] Add an `-update` flag to regenerate the golden files.
- [ ] Reformat `examples/` with the formatter, so they are fixed points of it.
- [ ] Fuzz the lexer and the parser, with the resource limits in CLAUDE.md. They must never panic, and accepted input must round-trip through the formatter.
- Done when: `go test ./syntax/... ./format/...` passes, and fuzzing runs for several minutes without failures.

## T15. Command line
- [ ] Create `cmd/goproof` with subcommands:
  - `goproof fmt [-l] [-w] [-d] files…`, with the flags of `gofmt`;
  - `goproof check files…`, which for now lexes and parses only, and reports diagnostics.
- [ ] Support `-color` (Appendix B). Exit with status 1 if there were errors.
- [ ] Write the errorcheck harness for `examples/errors/` (see its README): run the checker on each file, and match `// ERROR` and `// WARNING` comments against the diagnostics, line by line. Run only the files whose rules are implemented so far, starting with `lexical.gp` and `syntax.gp`.
- Done when: `goproof fmt` and `goproof check` work on `examples/`, and the harness passes for the M3 files.

## T16. Review
- [ ] Bring the spec in line with what was built:
  - settle the keyword list (§4.5 says it may still change);
  - fix the grammar productions that turned out ambiguous or incomplete;
  - keep `doc/grammar.asdl` in line with the AST, and validate it with `scripts/validate_asdl.py`;
  - record any decisions made in T3–T13.
- [ ] Check the AST against the needs of M4: positions for every diagnostic, and enough structure for the elaborator.
- [ ] Update `Roadmap.md`, `CLAUDE.md`, and `examples/errors/README.md`.
- Done when: the frontend, the spec, and the documentation agree.
