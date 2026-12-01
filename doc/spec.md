# The Goproof Language Specification

Draft. This document is written during milestone M1. Sections marked *TBD* are filled in by later tasks of [todo1.md](../todo1.md).

## 1. Introduction

Goproof is a proof assistant based on dependent type theory, with syntax modeled on Go. This document defines the source language: its lexical structure, grammar, and informal semantics. It also defines how the source language maps to the core type theory checked by the kernel.

Where Goproof follows Go, this specification says so and gives the details briefly. Where it differs, the difference is stated explicitly.

## 2. Notation

The syntax is given in Extended Backus-Naur Form (EBNF), in the same notation as the Go specification:

```
Syntax      = { Production } .
Production  = production_name "=" [ Expression ] "." .
Expression  = Term { "|" Term } .
Term        = Factor { Factor } .
Factor      = production_name | token [ "…" token ] | Group | Option | Repetition .
Group       = "(" Expression ")" .
Option      = "[" Expression "]" .
Repetition  = "{" Expression "}" .
```

Productions are expressions built from terms and the following operators, in increasing precedence:

```
|   alternation
()  grouping
[]  option (0 or 1 times)
{}  repetition (0 to n times)
```

Lowercase production names identify lexical (terminal) tokens. Non-terminals are in CamelCase. Lexical tokens are enclosed in double quotes `""` or back quotes ``` `` ```.

The form `a … b` stands for the set of characters from `a` through `b` as alternatives.

## 3. Source code representation

Source code is Unicode text encoded in UTF-8. A source file has the extension `.gp`. As in Go, the text is not canonicalized: a single accented code point is distinct from the same character built from an accent and a letter.

A byte order mark (U+FEFF) is ignored if it is the first code point in the file. It is not allowed anywhere else.

### 3.1 Characters

```
newline        = /* the Unicode code point U+000A */ .
unicode_char   = /* an arbitrary Unicode code point except newline */ .
unicode_letter = /* a code point allowed by the letter rule below */ .
subscript      = /* U+2080 … U+2089 (₀ … ₉) and U+2090 … U+209C (ₐ … ₜ) */ .
```

**Letter rule.** A code point is a `unicode_letter` if it satisfies one of the following:

1. Its General Category is Lu, Ll, Lt, or Lo, and its Script property is Latin, Greek, or Cyrillic:
   - **Latin**, including all extended Latin: Latin-1 Supplement, Latin Extended-A through -G, Latin Extended Additional, and IPA Extensions. For example `é`, `ß`, `ł`, `ő`, `ŋ`, and `ỹ`.
   - **Greek**, including Greek Extended. For example `α`, `λ`, `Ω`, and `ἀ`.
   - **Cyrillic**, including Cyrillic Supplement and Cyrillic Extended-A through -D. For example `ж`, `Я`, `ї`, and `ђ`.
2. It is a letter in the **Letterlike Symbols** block (U+2100–214F), with General Category Lu, Ll, Lt, or Lo. Examples are the number sets `ℕ ℤ ℚ ℝ ℂ ℍ ℙ`, the cardinals `ℵ ℶ`, `ℓ ℏ`, and the script capitals `ℒ ℱ ℋ ℰ`. Symbols in the block that are not letters, such as `℃`, `№`, or `℘` (a math symbol, U+2118), are excluded.
3. It is in the **Mathematical Alphanumeric Symbols** block (U+1D400–1D7FF), with General Category Lu, Ll, or Nd. Examples are `𝔤 𝔪 𝒪 𝕜 𝓝 𝐱` and `𝟙`. The styled digits may start an identifier, so `𝟙` alone is an identifier.

The following are excluded even when rule 1 would accept them:
- **Modifier letters** (General Category Lm), such as the superscripts `ᵀ ⁱ ⁿ ᵃ ᵅ` and `ʰ`. They are kept free for postfix notation such as `Aᵀ`. The ordinal indicators `ª` and `º` (U+00AA, U+00BA) are excluded for the same reason. The subscripts `ₐ … ₜ` are Lm too, but they are allowed through the separate `subscript` production.
- **Fullwidth Latin letters** (U+FF21–FF3A and U+FF41–FF5A), such as `Ａ` and `ｂ`. They are copies of ASCII letters.
- **The Ohm, Kelvin, and Angstrom signs** (U+2126, U+212A, U+212B). Unicode defines them as duplicates of `Ω`, `K`, and `Å`.

All other characters are rejected in identifiers. Unlike Go, ordinary digits in identifiers are limited to ASCII `0`–`9`.

### 3.2 Letters and digits

```
letter        = unicode_letter | "_" .
decimal_digit = "0" … "9" .
binary_digit  = "0" | "1" .
octal_digit   = "0" … "7" .
hex_digit     = "0" … "9" | "A" … "F" | "a" … "f" .
```

Greek letters such as `α` and `β`, and mathematical letters such as `ℕ`, `ℵ`, and `𝔤`, can be used in identifiers. So can Cyrillic letters, as in `доказательство`, and accented Latin letters, as in `théorème` or `Gödel`.

## 4. Lexical elements

### 4.1 Comments

Comments are the same as in Go:

1. *Line comments* start with `//` and stop at the end of the line.
2. *General comments* start with `/*` and stop at the first following `*/`. They do not nest.

A comment cannot start inside a character or string literal, or inside another comment. A general comment containing no newlines acts like a space. Any other comment acts like a newline.

*Doc comments* follow Go's convention. A doc comment is the comment group directly before a top-level declaration, with no blank line in between. It documents that declaration. A comment group directly before the `package` clause documents the package.

### 4.2 Tokens

Tokens form the vocabulary of the language. There are seven classes:
- identifiers
- keywords
- operators and punctuation
- literals
- directives
- attributes
- semicolons (explicit or inserted, see §4.3)

*White space* is formed from spaces (U+0020), horizontal tabs (U+0009), carriage returns (U+000D), and newlines (U+000A). It is ignored except where it separates tokens that would otherwise combine into one token, and except that a newline or end of file may trigger semicolon insertion.

The text is broken into tokens by taking the longest sequence of characters that forms a valid token at each point.

### 4.3 Semicolons

Like Go, the formal grammar uses semicolons `;` as terminators in many productions, and source code may omit most of them. The rule is Go's, with the token set adapted to Goproof:

1. When the input is broken into tokens, a semicolon is automatically inserted into the token stream immediately after a line's final token if that token is
   - an identifier;
   - an integer, character, or string literal;
   - one of the keywords `break`, `continue`, `fallthrough`, `return`, `sorry`, `Prop`, `Type`, or `Sort`;
   - one of the punctuation `)`, `]`, or `}`.
2. To allow complex constructs to occupy a single line, a semicolon may be omitted before a closing `)` or `}`.

Consequences, all the same as in Go:
- The opening brace of a block must be on the same line as the construct it belongs to. This includes the body of `func`, `theorem`, and `proof`, and the constructor list of `inductive`.
- An expression split across lines must break after a binary operator or after an opening bracket, never before.
- Each line inside an `inductive` declaration, a `struct`, an `interface`, or a `proof` block ends with a semicolon. Constructors, fields, and tactics are therefore separated by newlines.

```go
theorem addZero(n Nat) add(n, zero) == n {   // brace on the same line
    proof {
        induction n              // ";" inserted after identifier
        case zero: rfl           // ";" inserted after identifier
        case succ(k, ih): simp [add]; rewrite ih
    }
}
```

### 4.4 Identifiers

Identifiers name declarations, variables, constructors, fields, and tactics. An identifier is a sequence of letters, digits, and subscripts that starts with a letter. It may end with one or more primes.

```
identifier = letter { letter | decimal_digit | subscript } { "'" } .
```

```
a    _x9    natAdd    αβ    x₁    h'    ih''    Gödel    лемма    ℕ    𝔤    𝟙
```

Differences from Go:
- **Letters** are limited to the Latin, Greek, and Cyrillic scripts, the Letterlike Symbols block, and the Mathematical Alphanumeric Symbols block (§3.1). Go accepts letters from any script.
- **Subscripts** `₀ … ₉` and `ₐ … ₜ` may appear after the first character, as in `x₁` or `aₙ`.
- **Primes** `'` may end an identifier, as in `h'` or `ih''`. An apostrophe that directly follows an identifier character is a prime. Elsewhere it starts a character literal (§4.8). So `f('a')` is a call with a character argument, and `f(a')` is a call with the identifier `a'`.

  **A prime must not be followed directly by an identifier or a literal.** It is a lexical error if the character right after an identifier's last prime is a letter, a decimal digit, or a subscript. A space or punctuation must come between them. Without this rule, `x'a'` would lex as the two identifiers `x'` and `a'`, and `func(x'a')` would silently declare a parameter `x'` of type `a'`. An apostrophe after a prime is just another prime, so `x''a'` is rejected too.

The identifier `_` on its own is the *blank identifier*. It names nothing. Its meaning in patterns and terms (wildcard or hole) is defined in §5.

Whether an identifier is exported from its package is decided by Go's capitalization rule or by another rule. This is part of T3, in §6.

#### 4.4.1 Look-alike letters

Some allowed letters look the same as others but are different code points, so they form different identifiers. Examples are Latin `a` and Cyrillic `а`, Latin `o` and Greek `ο`, and plain `x` and mathematical bold `𝐱`. A proof could then appear to use a lemma that it does not actually use.

Such names are not errors. Instead, the checker reports a **warning** in each of the following cases:

1. **Mixed scripts.** An identifier contains letters from Cyrillic and also from Latin or Greek, as in `nаt` with a Cyrillic `а`. Letters from Letterlike Symbols, Mathematical Alphanumeric Symbols, and subscripts do not count toward any script. A mix of only Latin and Greek is allowed, because names such as `hα` and `fβ'` are normal in mathematics.
2. **Confusable identifiers.** Two different identifiers declared in the current package have the same *skeleton*. This covers top-level declarations, parameters, and local names, in all files of the package. Names from imported packages are not compared: the check is about the package being written, and an imported package has already been checked on its own. The skeleton is defined by Unicode Technical Standard #39, "Unicode Security Mechanisms", which maps each character to a representative of its look-alike class. For example, `x` and `𝐱` have the same skeleton, and so do the all-Latin `cop` and the all-Cyrillic `сор`. The warning is reported at the declaration that comes later, and it names the other identifier. Files are taken in order of their file names, as in Go.

The checker does not change or normalize identifiers. Warnings only point out names that may be confused. They cannot be suppressed. To get rid of a warning, rename the identifier.

### 4.5 Keywords

The following words are reserved and may not be used as identifiers.

All 25 of Go's keywords are reserved. This keeps Go programmers' expectations and leaves room for future use. Some of them have no meaning in Goproof yet. Using such a keyword is a syntax error.

```
break        default      func         interface    select
case         defer        go           map          struct
chan         else         goto         package      switch
const        fallthrough  if           range        type
continue     for          import       return       var
```

Goproof adds the following keywords:

```
axiom        exists       instance     proof        theorem
decreasing   forall       inductive    sorry        Prop
Sort         Type         Level
```

Unlike Go's predeclared types such as `int`, the universes `Prop`, `Type`, and `Sort` are keywords, as is the pseudo-type `Level` for universe level parameters. Their arguments are universe levels, not terms, so they need their own syntax (§5.2).

Tactic names are not keywords. Examples are `intro`, `exact`, `rfl`, `induction`, `simp`, and `calc`. They are ordinary identifiers, interpreted as tactics only inside a `proof` block (§7). Outside proof blocks they can be used as names freely.

Lean's `noncomputable` has no counterpart. Goproof generates no code, and evaluation (`#eval`, `#reduce`) is done by kernel reduction, which simply stops at axioms and other opaque constants. So there is nothing to mark.

T2–T4 may add or remove keywords from this list as the grammar is settled.

### 4.6 Operators and punctuation

The following character sequences are operators and punctuation:

```
+    &    &&   ==   !=   (    )
-    |    ||   <    <=   [    ]
*    ^    !    >    >=   {    }
/    <<   ->   <-   <->  ,    ;
%    >>   ~    =    :=   .    :
...
```

Compared with Go:
- **Added:**
  - `->` for implication and non-dependent function types;
  - `<->` for "if and only if";
  - `<-` for the reverse direction in `rewrite <- h`. Go uses `<-` for channel operations.
- **Removed:**
  - the assignment operators `+=`, `-=`, `&^=`, and the others like them;
  - `++`, `--`, and `&^`.

  Goproof has no mutable variables, so these have no meaning.
- **Changed:**
  - `^` is exponentiation, not exclusive or;
  - `~` is exclusive or (binary) and bitwise complement (unary), the two meanings Go gives to `^`. Go's use of `~` in type constraints has no counterpart.

Precedence and associativity are defined in §5.

Many mathematicians are used to Unicode notation, so the following Unicode characters are accepted as alternative spellings of ASCII tokens. They produce exactly the same token:

| Unicode | ASCII | | Unicode | ASCII |
|---|---|---|---|---|
| `→` U+2192 | `->` | | `≠` U+2260 | `!=` |
| `←` U+2190 | `<-` | | `≤` U+2264 | `<=` |
| `↔` U+2194 | `<->` | | `≥` U+2265 | `>=` |
| `∀` U+2200 | `forall` | | `¬` U+00AC | `!` |
| `∃` U+2203 | `exists` | | `∧` U+2227 | `&&` |
| `∨` U+2228 | `\|\|` | | | |

The Unicode forms are accepted only as a way of typing. The ASCII form is canonical:
- **Formatter.** The formatter (M9) always rewrites the Unicode forms to ASCII. There is no option to keep them, just as `gofmt` has no style options.
- **Display.** The checker shows goals, terms, and error messages in ASCII form.
- **Look-alikes.** Formatted code therefore never contains `∧` next to `^`, which is exponentiation (§5.7), or `∨` next to the letter `v`.

The alias table is closed. Other mathematical symbols, such as `∈`, `⊆`, `∘`, and `×`, are not aliases. They may become library notation in M10. Until then, Unicode characters outside this table are not operators. If such a character is not a letter, it is a lexical error.

The characters `?`, `$`, and `\` are reserved for future use. They appear in no token and are a lexical error outside comments and literals.

### 4.7 Integer literals

An integer literal is a sequence of digits representing a natural number constant. Its syntax is Go's:
- An optional prefix sets a non-decimal base: `0b` or `0B` for binary, `0o` or `0O` for octal, `0x` or `0X` for hexadecimal.
- A single `0` is considered a decimal zero.
- An underscore `_` may appear after a base prefix or between digits, for readability.

```
int_lit        = decimal_lit | binary_lit | octal_lit | hex_lit .
decimal_lit    = "0" | ( "1" … "9" ) [ [ "_" ] decimal_digits ] .
binary_lit     = "0" ( "b" | "B" ) [ "_" ] binary_digits .
octal_lit      = "0" ( "o" | "O" ) [ "_" ] octal_digits .
hex_lit        = "0" ( "x" | "X" ) [ "_" ] hex_digits .

decimal_digits = decimal_digit { [ "_" ] decimal_digit } .
binary_digits  = binary_digit { [ "_" ] binary_digit } .
octal_digits   = octal_digit { [ "_" ] octal_digit } .
hex_digits     = hex_digit { [ "_" ] hex_digit } .
```

```
42    4_294_967_296    0b1011    0o755    0xFF
```

Differences from Go:
- Integer literals have no bound. Their values are natural numbers of any size.
- The legacy octal form `0755` is not accepted. A leading zero followed by more digits is an error.
- Floating-point and imaginary literals do not exist. Text such as `1.5` or `1e9` is a lexical error, not `1` followed by `.5`. Rational and real numbers are library types, not built into the language.

How a literal gets its type (`Nat`, `Int`, or another type with a numeral instance) is defined in §5.

### 4.8 Character literals

A character literal represents one Unicode code point. It is written as one character or escape sequence in single quotes, with Go's rune-literal syntax and escapes:

```
char_lit         = "'" ( unicode_value | byte_value ) "'" .
unicode_value    = unicode_char | little_u_value | big_u_value | escaped_char .
byte_value       = octal_byte_value | hex_byte_value .
octal_byte_value = `\` octal_digit octal_digit octal_digit .
hex_byte_value   = `\` "x" hex_digit hex_digit .
little_u_value   = `\` "u" hex_digit hex_digit hex_digit hex_digit .
big_u_value      = `\` "U" hex_digit hex_digit hex_digit hex_digit
                           hex_digit hex_digit hex_digit hex_digit .
escaped_char     = `\` ( "a" | "b" | "f" | "n" | "r" | "t" | "v" | `\` | "'" | `"` ) .
```

A character literal can start only where an apostrophe cannot be a prime, as described in §4.4.

### 4.9 String literals

String literals are Go's. A *raw* string is written between back quotes, as in `` `abc` ``. It may span lines and has no escapes. An *interpreted* string is written between double quotes, as in `"abc\n"`, and uses the escapes of §4.8.

```
string_lit             = raw_string_lit | interpreted_string_lit .
raw_string_lit         = "`" { unicode_char | newline } "`" .
interpreted_string_lit = `"` { unicode_value | byte_value } `"` .
```

As in Go, carriage returns inside raw strings are discarded.

### 4.10 Directives

A directive is a top-level command to the checker. It is not a declaration and adds nothing to the environment. It is written as `#` immediately followed by an identifier:

```
directive = "#" identifier .
```

```
#check   #eval   #reduce   #print
```

The `#` cannot appear in any other token. The set of directives and their arguments are defined in §6.

### 4.11 Attributes

An attribute attaches metadata to a declaration, for example marking a lemma for use by `simp`. It is written as `@` immediately followed by an identifier:

```
attribute = "@" identifier .
```

```
@simp
theorem addZero(n Nat) add(n, zero) == n { … }
```

The `@` cannot appear in any other token. Where attributes may appear and which ones exist are defined in §6.

## 5. Terms and types

In dependent type theory, types are terms. Goproof therefore has a single syntactic category, the *expression*, for values, types, propositions, and proofs. `Nat`, `zero`, `add(n, zero) == n`, and a proof of that equation are all expressions. Whether an expression denotes a type is decided by the elaborator, not by the parser.

This section gives the syntax of expressions and their meaning in terms of the core theory. Precise typing rules are in §8.

### 5.1 Names and selectors

An operand name is an identifier. It refers to a local variable, a declaration of the current package, or a predeclared name. The blank identifier `_` as an expression is a *hole*: a term the elaborator must infer, as in `f[_, Nat](x)`. An unsolved hole is an error.

A *selector* `x.f` has these meanings, tried in order:
1. If `x` is an imported package name, `x.f` is the declaration `f` exported by that package, as in `nat.add`.
2. If `x` is an inductive type, `x.f` is its constructor or associated declaration `f`, as in `Vec.nil`.
3. If the type of `x` is a structure (§6) with a field `f`, `x.f` is the projection of that field. This includes single-constructor inductive types with named constructor parameters, so `h.left` projects a proof of `A && B`.
4. If a method `f` is declared for the head type of `x`'s type, `x.f` is that method applied to `x`. Method declarations, similar to Go's, are defined in §6. For example, `xs.length()` stands for `length(xs)`.

### 5.2 Universes

```
Universe = "Prop" | "Type" [ "(" Level ")" ] | "Sort" "(" Level ")" .
Level    = int_lit | identifier | Level "+" int_lit
         | "max" "(" Level "," Level ")" | "imax" "(" Level "," Level ")"
         | "(" Level ")" .
```

| Syntax | Core | Meaning |
|---|---|---|
| `Prop` | `Sort 0` | propositions; impredicative and proof-irrelevant |
| `Type` | `Sort 1` | the type of ordinary types such as `Nat` |
| `Type(n)` | `Sort (n+1)` | higher universes |
| `Sort(u)` | `Sort u` | any universe, including `Prop` |

A universe *level* is a natural number literal, a level parameter, `u + n`, `max(u, v)`, or `imax(u, v)`. The names `max` and `imax` are special only inside a level.

Level parameters are declared first in a bracketed parameter list (§5.3), with the pseudo-type `Level`:

```go
func id[u Level, A Sort(u)](x A) A { x }
```

`Level` is a keyword. Level arguments are normally inferred.
- **Explicit levels.** Sometimes nothing determines a level, typically when it appears only in the result type. Then give it with a keyed bracket argument (§5.6), whose value is a level: `ULift[v: 2](A)`, `Category[v: 0](C)`.
- **Positional arguments.** Positional bracket arguments skip level parameters, so `id[Nat]` gives `A`, not `u`.
- **Undetermined levels.** If a level is still undetermined after a declaration has been elaborated, it is an error at that declaration. The message suggests a keyed argument. Levels are never set to a default, and they never silently become new level parameters of the declaration. Either would quietly change what the declaration states.

### 5.3 Function types

The dependent function type (Π-type) uses Go's function type syntax. Parameter names may be used in later parameter types and in the result type:

```go
func(n Nat) Vec[A](n)              // dependent: the result type mentions n
func(x, y Nat, h x <= y) Nat        // several parameters
func(Nat, Nat) Bool                 // unnamed parameters
Nat -> Nat -> Bool                  // arrow form
```

```
FuncType   = "func" Signature Expr .
Signature  = [ TypeParams ] Parameters .
TypeParams = "[" ParamList [ "," ] "]" .
Parameters = "(" [ ParamList [ "," ] ] ")" .
ParamList  = ParamDecl { "," ParamDecl } .
ParamDecl  = [ IdentifierList ] Expr .
IdentifierList = identifier { "," identifier } .
```

As in Go, within one parameter list either every parameter has a name or none does. In `func(a, b Nat)` both `a` and `b` are names of type `Nat`. In `func(A, B) C`, `A` and `B` are types. The name `_` declares a parameter that is not referenced.

**Currying.** A function of several parameters is the curried nest of single-parameter functions. `func(x A, y B) C` is the same type as `func(x A) func(y B) C`. The non-dependent arrow `A -> B` is the same type as `func(A) B`. It is right-associative, so `A -> B -> C` is `A -> (B -> C)`.

**Implicit parameters.** Parameters in square brackets are *implicit*. Arguments for them are normally inferred from the other arguments and from the expected type, the way Go infers type arguments of generic functions. Bracket parameters must be named.

```go
func[A Type](xs List[A]) Nat
```

**Instance parameters.** If a bracket parameter's type is an interface type (a type class, §6), the parameter is *instance-implicit*. Its argument is found by instance resolution, not by unification. Following Go's type constraints, the shorthand `[M Monoid]` stands for `[M T, _ Monoid[M]]`, where `T` is the type of `Monoid`'s parameter:

```go
func[M Monoid](xs List[M]) M        // = func[M Type, _ Monoid[M]](xs List[M]) M
```

**No auto-bound implicits.** Every variable must be declared, either as a parameter or by a package-level `var` declaration (§6.1). Writing `List[A]` with an undeclared `A` is an error, not an implicit declaration of `A`. This follows Go's explicitness, and it prevents a typo from silently becoming a new variable.

The result `Expr` of a function type extends as far to the right as possible: `func(n Nat) n + 0 == n` is the type `func(n Nat) (n + 0 == n)`.

### 5.4 Quantifiers

```
QuantExpr = "forall" Signature Expr | "exists" Parameters Expr .
```

`forall` is a synonym for `func` that reads better in propositions. `exists` builds the existential `Exists`. Several parameters nest:

```go
forall(n Nat) n + 0 == n                     // = func(n Nat) n + 0 == n
forall[A Type](xs List[A]) append(xs, nil) == xs
exists(n Nat) n > 0 && even(n)               // Exists(func(n Nat) n > 0 && even(n))
exists(x, y Nat) x < y                       // exists(x Nat) exists(y Nat) x < y
∀(ε ℝ) ε > 0 -> ∃(δ ℝ) δ > 0                 // Unicode forms of the same
```

Unlike in a function type, bare identifiers in a quantifier's parameter list are names with inferred types: `forall(x) P(x)`. A non-dependent implication is written with `->`. The body extends as far to the right as possible.

### 5.5 Function literals

A function literal (λ-abstraction) is Go's function literal. Its body is a block (§5.10):

```go
func(x Nat) Nat { x + 1 }           // full form
func(x Nat) { x + 1 }               // result type inferred
func(x) { x + 1 }                   // parameter type inferred
func[A Type](x A) A { x }           // with an implicit parameter
```

```
FuncLit = "func" Signature [ Expr ] Block .
```

In a function literal, a parameter list made only of bare identifiers declares names, as in quantifiers. So `func(x) { … }` has one parameter named `x`, while the type `func(A) B` has one unnamed parameter of type `A`. The parser tells a literal from a type by the block that follows the signature or result. See §5.12 for the contexts where a `{` ends an expression instead.

A literal with several parameters is curried just like its type: `func(x, y Nat) { x + y }` is `func(x Nat) { func(y Nat) { x + y } }`.

### 5.6 Application and conversion

```
Arguments = "(" [ ExprList [ "," ] ] ")" .
TypeArgs  = "[" TypeArg { "," TypeArg } [ "," ] "]" .
TypeArg   = [ identifier ":" ] Expr .
ExprList  = Expr { "," Expr } .
```

**Application** uses Go's call syntax: `f(a, b)`. Because functions are curried, `f(a, b)` is `f(a)(b)`, and *partial application* is allowed: if `add` has type `Nat -> Nat -> Nat`, then `add(1)` has type `Nat -> Nat`. An empty argument list does nothing: `f()` is `f`. So a constant may be written with or without `()`, as in `nil` or `nil()`.

**Implicit arguments.** When a function with implicit parameters is used, arguments for those parameters are inserted and inferred automatically. To give them explicitly, write them in brackets before the ordinary arguments, as in Go's generic instantiation. Bracket arguments are positional or keyed, as in Go's composite literals, and one bracket list may not mix the two:
- **Positional.** Positional arguments are matched in order to the implicit parameters, skipping level parameters. `_` leaves a position to inference. Trailing implicit parameters may be left out.
- **Keyed.** A keyed argument `name: e` names an implicit parameter, a level parameter, or a named instance parameter. Any implicit parameter that is not named is inferred. For a level parameter, `e` is a level (§5.2).

```go
length[Nat](xs)
cons[_](x, xs)          // same as cons(x, xs)
fold[B: Nat](f, z, xs)  // give only the parameter B
ULift[v: 2](A)          // explicit universe level
```

As in Go, `e[…]` after an expression is parsed as one syntactic form. The elaborator decides between two meanings. If `e` has implicit parameters, it is explicit instantiation. Otherwise it is index notation, resolved through an interface in the standard library (M10).

**Conversion.** If `T` is a type, not a function, then `T(e)` is a *conversion*, as in Go. It elaborates `e` with expected type `T` and inserts a coercion if needed. It is how a type annotation is written:

```go
Int(n)              // coerce a natural number to an integer
Nat(5)              // the literal 5 at type Nat
(A && B)(h)         // check that h proves A && B
```

The elaborator tells conversion from application by the type of `T`. If it is a function type, `T(e)` is an application. If it is a universe, `T(e)` is a conversion, which then takes exactly one argument.

### 5.7 Operators

Operators combine operands into expressions. Unary operators have the highest precedence after `^`. Binary operators group as follows, from highest to lowest:

| Precedence | Operators | Associativity |
|---|---|---|
| 8 | `^` | right |
| 7 | unary `!`, `-`, `~` | prefix |
| 6 | `*` `/` `%` `<<` `>>` `&` | left |
| 5 | `+` `-` `\|` `~` | left |
| 4 | `==` `!=` `<` `<=` `>` `>=` | none |
| 3 | `&&` | right |
| 2 | `\|\|` | right |
| 1 | `->` | right |
| 0 | `<->` | none |

Function types and quantifiers have even lower precedence: their body extends as far to the right as possible. Function literals, `if`, and `switch` end with `}` and act as operands.

```
Expr       = UnaryExpr | Expr binary_op Expr | FuncType | QuantExpr .
UnaryExpr  = PowerExpr | unary_op UnaryExpr .
PowerExpr  = PrimaryExpr [ "^" UnaryExpr ] .
binary_op  = "||" | "&&" | "->" | "<->" | rel_op | add_op | mul_op .
rel_op     = "==" | "!=" | "<" | "<=" | ">" | ">=" .
add_op     = "+" | "-" | "|" | "~" .
mul_op     = "*" | "/" | "%" | "<<" | ">>" | "&" .
unary_op   = "-" | "!" | "~" .
```

Differences from Go:
- **`^` is exponentiation**, not exclusive or. It binds tighter than unary minus, so `-x^2` is `-(x^2)`, and it is right-associative, so `x^y^z` is `x^(y^z)`. The right operand may carry a sign: `x^-1`.
- **Comparisons do not associate.** `a == b == c` is a syntax error; write `a == b && b == c`.
- **`~` takes over Go's `^`.** Binary `a ~ b` is exclusive or, at the same precedence as `+` and `|`, where Go puts binary `^`. Unary `~a` is bitwise complement.
- **`&&` and `||` are right-associative**, matching how `And` and `Or` nest. Go's left association makes no difference for Booleans, but here these operators build propositions.
- **`->` and `<->`** are new. `<->` binds loosest of all binary operators, as in Lean, so `A -> B <-> C` is `(A -> B) <-> C`.

As in Go, unary operators bind tighter than binary ones, so `!a == b` is `(!a) == b`. Write `a != b` or `!(a == b)` for the negated equation.

**Meaning.** The logical operators are built in. The arithmetic and bitwise operators go through interfaces in the standard library (M10). Until then, they are defined only for `Nat`.

| Syntax | Meaning |
|---|---|
| `a == b` | `Eq(a, b)`, a proposition |
| `a != b` | `!(a == b)` |
| `A && B`, `A \|\| B`, `!A` | `And(A, B)`, `Or(A, B)`, `Not(A)`; always propositions |
| `A -> B` | `func(A) B` |
| `A <-> B` | `Iff(A, B)` |
| `a < b`, `a <= b` | the less-than and less-or-equal interfaces |
| `a > b`, `a >= b` | `b < a`, `b <= a` |
| `a + b`, `a - b`, `a * b`, `a / b`, `a % b`, `a ^ b`, `-a` | the arithmetic interfaces |
| `a & b`, `a \| b`, `a ~ b`, `a << b`, `a >> b`, `~a` | the bitwise interfaces: and, or, exclusive or, shifts, complement (reserved for library use) |

Unlike in Go, `==` produces a proposition, not a `Bool`. `if` accepts a decidable proposition (§5.11), so `if x == y { … }` works as expected.

**Logical operators build propositions.** Like `==`, the operators `&&`, `||`, and `!` always build propositions. Their operands must be propositions, and they are never overloaded on `Bool`:
- **Booleans as operands.** A `Bool` operand `b` is converted to the proposition `b == true`, so `even(n) && x < y` is a proposition whichever way round it is written.
- **Boolean operations.** These are ordinary functions of the standard library: `and(a, b)`, `or(a, b)`, and `not(a)`.
- **Decidability.** `decide(P)` turns a decidable proposition into a `Bool`.

This keeps the type of an expression independent of the order of its operands, and a displayed goal `a && b` always means `And`. Go code such as `if a && b { … }` still reads the same, because `if` decides the proposition.

### 5.8 Literals

```
Literal = int_lit | char_lit | string_lit .
```

An integer literal elaborates to its value at the expected type, provided that type has a numeral instance (M10). Without an expected type, it is a `Nat`. Character and string literals have the standard library types `Char` and `String`.

### 5.9 Composite literals

A composite literal builds a value of a single-constructor inductive type. Structures (§6) are the common case, but the same syntax builds `And`, `Exists`, and similar types. As in Go, the elements are positional or keyed by field name. Keys name the constructor's parameters:

```go
Point{1, 2}
Point{x: 1, y: 2}
And{h1, h2}                     // a proof of A && B
And{left: h1, right: h2}
```

When the expected type is known, the type may be omitted. This *anonymous constructor* generalizes Go's elision of the type in nested composite literals:

```go
{h1, h2}                        // proves A && B
{3, h}                          // proves exists(n Nat) P(n), given h proving P(3)
{x, hx, hy}                     // = {x, {hx, hy}}: extra elements nest into the last field
```

```
CompositeLit = PrimaryExpr LiteralValue | LiteralValue .
LiteralValue = "{" [ ElementList [ "," ] ] "}" .
ElementList  = Element { "," Element } .
Element      = [ identifier ":" ] Expr .
```

### 5.10 Blocks and local definitions

A *block* is a sequence of local definitions followed by a final expression, which is the value of the block. There is no `return`. Every block yields exactly one value, so there is nothing to return early from.

```go
func(n Nat) Nat {
    m := n * n
    var k Nat = m + 1
    k * k
}
```

```
Block     = "{" BlockBody "}" .
BlockBody = { LocalDecl ";" } Expr [ ";" ] .
LocalDecl = IdentifierList ":=" ExprList
          | "var" IdentifierList Expr "=" ExprList .
```

`x := e` and `var x T = e` define local names, which stand for `let` in the core. The value stays visible to the type checker, so `x` unfolds to `e`. The forms follow Go:
- Several names may be defined at once: `a, b := e1, e2`.
- **Destructuring.** As with Go's multi-value function calls, several names with a *single* right-hand side take the value apart. The value must be of a single-constructor type, and each name gets one constructor argument. The last name takes the rest, nested as in anonymous constructors.

```go
n, hn := h          // h proves exists(n Nat) P(n); now hn proves P(n)
l, r := hab         // hab proves A && B
```

Destructuring is a `switch` with one case (§5.11). In proofs it follows the elimination rules of §8: an existential can be taken apart only when the block's value is itself a proof.

### 5.11 Conditional and switch expressions

**`if`** is an expression, so `else` is required:

```go
if n == 0 { 1 } else { n * f(n - 1) }
if h := n == 0 { a(h) } else { b(h) }       // h proves n == 0, or proves !(n == 0)
```

```
IfExpr = "if" [ identifier ":=" ] Expr Block "else" ( IfExpr | Block ) .
```

The condition is a decidable proposition. A `Bool` condition `b` is converted to `b == true`. With `h := c`, the condition is named. `h` proves `c` in the first branch and `!c` in the second. This differs from Go, where `if x := f(); cond` declares an ordinary variable. Goproof has no such form.

**`switch`** analyzes values by pattern matching. It generalizes Go's expression `switch`: Go's cases compare the value with other values, while Goproof's cases are patterns that can also bind variables. Like `if`, it is an expression:

```go
switch n {
case zero:    m
case succ(k): succ(add(m, k))
}

switch xs, ys {                 // several values at once
case nil, _:                  ys
case _, nil:                  xs
case cons(x, xs'), cons(y, ys'):  …
}
```

```
SwitchExpr  = "switch" ExprList "{" { CaseClause } "}" .
CaseClause  = ( "case" PatternAlts | "default" ) ":" BlockBody .
PatternAlts = PatternList { "|" PatternList } .
PatternList = Pattern { "," Pattern } .
Pattern     = SimplePattern [ "+" int_lit ] .
SimplePattern = "_" | Literal | PatternName [ TypeArgs ] [ "(" [ PatternList [ "," ] ] ")" ]
              | "{" [ PatternList [ "," ] ] "}" | "(" Pattern ")" .
PatternName = identifier { "." identifier } .
```

- **Commas separate scrutinees.** In a switch over several values, each case has one pattern per value, separated by commas. *Unlike* Go's `case a, b:`, a comma does not mean "a or b". Alternatives are written with `|`: `case zero | succ(zero): …`. Each alternative must bind the same names with the same types.
- **Patterns.**
  - A pattern name that resolves to a constructor is a constructor pattern, as in `zero`, `nil`, or `Vec.nil`. Any other unqualified name is a variable.
  - `_` matches anything.
  - Constructor patterns nest: `cons(x, cons(y, _))`.
  - `{p, q}` matches a single-constructor value, as an anonymous constructor does.
  - Literals match by equality.
  - `p + k` matches a natural number at least `k`, binding `p` to the remainder: `case n + 1:`.
- **Case bodies.** `default:` matches everything, like `case _, …, _:`. A case body is a block body, without braces, running up to the next `case` or the closing `}`.
- **Order and coverage.** Cases are tried in order. A switch must cover every value. Go's `fallthrough` is not supported. Coverage checking and compilation to recursors are defined with recursion in §6 and M6.

### 5.12 Header contexts

In some positions a `{` must start the block that follows, not continue the expression. These are the *header contexts*:
- the result type of a `func`, `theorem`, or similar declaration (§6);
- the result type of a function literal;
- the condition of `if`;
- the scrutinees of `switch`.

Within a header context, at the outermost level of parentheses, composite literals and function literals are not recognized. In particular, `func(…) R` there is always a function type. This is Go's rule for `if` and `switch` headers, extended to result types because types and expressions share one syntax. To use such a literal in a header, parenthesize it:

```go
theorem t(n Nat) add(n, zero) == n { … }          // "n {" does not start a composite literal
if p == (Point{0, 0}) { … } else { … }
```

### 5.13 Proof expressions and `sorry`

`proof { … }` is an expression. It has the type expected at its position, and the tactics inside (§7) construct its value. `sorry` is an expression of any type that stands for a missing proof or term. A declaration that uses `sorry` is accepted with a warning, and it cannot be relied on (§8).

### 5.14 Grammar summary

```
Expr        = UnaryExpr | Expr binary_op Expr | FuncType | QuantExpr .
UnaryExpr   = PowerExpr | unary_op UnaryExpr .
PowerExpr   = PrimaryExpr [ "^" UnaryExpr ] .
PrimaryExpr = Operand
            | PrimaryExpr Selector
            | PrimaryExpr TypeArgs
            | PrimaryExpr Arguments
            | PrimaryExpr LiteralValue .
Operand     = Literal | identifier | "_" | "sorry" | Universe
            | "(" Expr ")" | LiteralValue | FuncLit
            | IfExpr | SwitchExpr | ProofExpr .
Selector    = "." identifier .
ProofExpr   = "proof" "{" TacticSeq "}" .          /* §7 */
```

The productions `Universe`, `Level`, `FuncType`, `Signature`, `QuantExpr`, `FuncLit`, `Arguments`, `TypeArgs`, `LiteralValue`, `Block`, `IfExpr`, and `SwitchExpr` are given in §5.2–§5.11.

## 6. Declarations

*TBD (T3).* Packages, imports, visibility, `func`, `theorem`, `axiom`, `inductive`, `struct`, `interface`, instances, recursion, directives, and attributes.

### 6.1 Variable declarations

A package-level `var` declaration declares *variables*. A variable is shared by the declarations that follow it, so related theorems need not repeat the same parameters. This plays the role of Lean's `variable` command, and replaces auto-bound implicits.

```go
var [A Type]
var xs, ys List[A]

theorem appendNil() append(xs, nil) == xs { … }
// is the same as:
theorem appendNil[A Type](xs List[A]) append(xs, nil) == xs { … }
```

```
VarDecl = "var" ( VarSpec | "(" { VarSpec ";" } ")" ) .
VarSpec = IdentifierList Expr | TypeParams .
```

- **Kind.** `var x T` declares an explicit variable. `var [A Type]` declares an implicit one, and `var [M Monoid]` an instance-implicit one, with the same shorthand as in bracket parameters (§5.3). As in Go, `var ( … )` groups several specifications.
- **Scope.** A variable is in scope from its declaration to the end of the file. Unlike other package-level names, it is not visible in other files of the package, and it is never exported. A variable's type may use variables declared earlier.
- **Inclusion.** A declaration receives a variable as a parameter if any of the following holds:
  - the variable is mentioned in the declaration's signature (its parameter types or result type);
  - the variable is mentioned in the type of another included variable;
  - it is an instance variable whose type mentions only included variables.

  Included variables are added before the declaration's own parameters, in the order they were declared, and they keep their kind. Above, `ys` is not mentioned, so `appendNil` does not get it.
- **Body-only use is an error.** Mentioning a variable only in a declaration's body, not in its signature, is an error. So a theorem's statement never depends on how it is proved. To use such a variable, mention it in the signature.
- **No initializer.** At package level, `var` has no `= e` part. A local `var x T = e` inside a block (§5.10) is a different construct: a local definition.
- **No shadowing.** A declaration's own parameter may not have the name of a variable in scope.

## 7. Tactics

*TBD (T4).*

## 8. Semantics

*TBD (T5).*

## Appendix A. Open questions


None at present.
