# The Goproof Language Specification

Draft. This document was written during milestone M1, and is updated as later milestones settle details.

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
   - one of the punctuation `)`, `]`, or `}`;
   - an attribute (§4.11).
2. To allow complex constructs to occupy a single line, a semicolon may be omitted before a closing `)` or `}`.

Consequences, all the same as in Go:
- The opening brace of a block must be on the same line as the construct it belongs to. This includes the body of `func`, `theorem`, and `proof`, and the constructor list of `inductive`.
- An expression split across lines must break after a binary operator or after an opening bracket, never before.
- Each line inside an `inductive` declaration, a `struct`, an `interface`, or a `proof` block ends with a semicolon. Constructors, fields, and tactics are therefore separated by newlines.

```go
theorem addZero(n Nat) add(n, Zero) == n {   // brace on the same line
    induction n {                            // brace on the same line
    case Zero: rfl                           // ";" inserted after identifier
    case Succ(k, ih): simp add; rewrite ih
    }                                        // ";" inserted after "}"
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

  **A prime must not be followed directly by a letter, digit, or subscript.** It is a lexical error if the character right after an identifier's last prime is a letter, a decimal digit, or a subscript. A space or punctuation must come between them. Without this rule, `x'a'` would lex as the two identifiers `x'` and `a'`, and `func(x'a')` would silently declare a parameter `x'` of type `a'`. An apostrophe after a prime is just another prime, so `x''a'` is rejected too.

The identifier `_` on its own is the *blank identifier*. It names nothing. Its meaning in patterns and terms (wildcard or hole) is defined in §5.

As in Go, an identifier is exported from its package if it starts with an uppercase letter (§6.3).

#### 4.4.1 Look-alike letters

Some allowed letters look the same as others but are different code points, so they form different identifiers. Examples are Latin `a` and Cyrillic `а`, Latin `o` and Greek `ο`, and plain `x` and mathematical bold `𝐱`. A proof could then appear to use a lemma that it does not actually use.

Such names are not errors. Instead, the checker reports a **warning** in each of the following cases:

1. **Mixed scripts.** An identifier contains letters from Cyrillic and also from Latin or Greek, as in `nаt` with a Cyrillic `а`. Letters from Letterlike Symbols, Mathematical Alphanumeric Symbols, and subscripts do not count toward any script. A mix of only Latin and Greek is allowed, because names such as `hα` and `fβ'` are normal in mathematics. The warning is reported once per file, at the first occurrence of the identifier.
2. **Confusable identifiers.** Two different identifiers declared in the current package have the same *skeleton*. This covers top-level declarations, parameters, and local names, in all files of the package. Names from imported packages are not compared: the check is about the package being written, and an imported package has already been checked on its own. The skeleton is defined by Unicode Technical Standard #39, "Unicode Security Mechanisms", which maps each character to a representative of its look-alike class. The checker uses the data of Unicode 16.0. For example, `x` and `𝐱` have the same skeleton, and so do the all-Latin `cop` and the all-Cyrillic `сор`. The warning is reported at the declaration that comes later, and it names the other identifier. Files are taken in order of their file names, as in Go.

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

Tactic names are not keywords. Examples are `intro`, `exact`, `rfl`, `induction`, `simp`, and `calc`. They are ordinary identifiers, interpreted as tactics only at the start of a tactic in a tactic block (§7.2). Elsewhere they can be used as names freely.

Lean's `noncomputable` has no counterpart. Goproof generates no code, and evaluation (`#eval`, `#reduce`) is done by kernel reduction, which simply stops at axioms and other opaque constants. So there is nothing to mark.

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
- **Formatter.** The formatter (M3) always rewrites the Unicode forms to ASCII. There is no option to keep them, just as `gofmt` has no style options.
- **Display.** The checker shows goals, terms, and error messages in ASCII form.
- **Look-alikes.** Formatted code therefore never contains `∧` next to `^`, which is exponentiation (§5.7), or `∨` next to the letter `v`.

The alias table is closed. Other mathematical symbols, such as `∈`, `⊆`, `∘`, and `×`, are not aliases. They may become library notation later. Until then, Unicode characters outside this table are not operators. If such a character is not a letter, it is a lexical error.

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
#check   #eval   #reduce   #print   #axioms
```

The `#` cannot appear in any other token. The set of directives and their arguments are defined in §6.11.

### 4.11 Attributes

An attribute attaches metadata to a declaration, for example marking a lemma for use by `simp`. It is written as `@` immediately followed by an identifier:

```
attribute = "@" identifier .
```

```
@simp
theorem addZero(n Nat) add(n, Zero) == n { … }
```

The `@` cannot appear in any other token. Where attributes may appear and which ones exist are defined in §6.10.

## 5. Terms and types

In dependent type theory, types are terms. Goproof therefore has a single syntactic category, the *expression*, for values, types, propositions, and proofs. `Nat`, `Zero`, `add(n, Zero) == n`, and a proof of that equation are all expressions. Whether an expression denotes a type is decided by the elaborator, not by the parser.

This section gives the syntax of expressions and their meaning in terms of the core theory. Precise typing rules are in §8.

### 5.1 Names and selectors

An operand name is an identifier. It is resolved in this order:
1. a local name: a parameter, local definition, or pattern variable;
2. a `var` variable (§6.4);
3. a declaration of the current package, or of a package imported with `.`;
4. a predeclared name (§6.13);
5. a constructor of the expected type. If the expected type is known and its head is an inductive type `T` with a constructor `c`, then an unqualified `c` means `T.c`. This also applies in patterns, where the expected type is the type of the value being matched. It generalizes Go's elision of types in composite literals (§5.9). An unqualified constructor with no expected type is an error.

The blank identifier `_` as an expression is a *hole*: a term the elaborator must infer, as in `f[_, Nat](x)`. An unsolved hole is an error.

A *selector* `x.f` has these meanings, tried in order:
1. If `x` is an imported package name, `x.f` is the declaration `f` exported by that package, as in `nat.Add`.
2. If `x` is a type, `x.f` is a constructor, eliminator, or method in the type's namespace, as in `Vec.Nil` (§6.7.2) or `List.length` (§6.5).
3. If the type of `x` is a structure (§6.7.3) with a field `f`, `x.f` is the projection of that field. This includes single-constructor inductive types with named constructor parameters, so `h.left` projects a proof of `A && B`.
4. If `x` names a function or theorem, as `f` or `T.f`, and `f` is `Unfold` or `Eq` followed by a number, `x.f` is an equation theorem in the function's namespace (§8.6), as in `add.Eq1` or `Nat.Double.Unfold`. These names are reserved there. Other selectors on a function's name are selectors on its value.
5. If a method `f` is declared for the head type of `x`'s type, `x.f` is that method applied to `x`. Method declarations, similar to Go's, are defined in §6.5. For example, `xs.length()` stands for `List.length(xs)`.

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

Level parameters are declared in a bracketed parameter list (§5.3), with the pseudo-type `Level`, before the other bracket parameters:

```go
func id[u Level, A Sort(u)](x A) A { x }
var [u, v Level]
```

`Level` is a keyword, and the grammar allows it only as the type of a bracket parameter (`TypeParamDecl`, §5.3). It is not an expression: `func(u Level) …`, a result type `Level`, and `Level -> Prop` are syntax errors. So is a level parameter after another bracket parameter, as in `[A Type, u Level]`. Level arguments are normally inferred.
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
TypeParams = "[" TypeParamDecl { "," TypeParamDecl } [ "," ] "]" .
TypeParamDecl = IdentifierList ( Expr | "Level" ) .
Parameters = "(" [ ParamList [ "," ] ] ")" .
ParamList  = ParamDecl { "," ParamDecl } .
ParamDecl  = [ IdentifierList ] Expr .
IdentifierList = identifier { "," identifier } .
```

As in Go, within one parameter list either every parameter has a name or none does. In `func(a, b Nat)` both `a` and `b` are names of type `Nat`. In `func(A, B) C`, `A` and `B` are types. The name `_` declares a parameter that is not referenced.

**Currying.** A function of several parameters is the curried nest of single-parameter functions. `func(x A, y B) C` is the same type as `func(x A) func(y B) C`. The non-dependent arrow `A -> B` is the same type as `func(A) B`. It is right-associative, so `A -> B -> C` is `A -> (B -> C)`.

**Implicit parameters.** Parameters in square brackets are *implicit*. Arguments for them are normally inferred from the other arguments and from the expected type, the way Go infers type arguments of generic functions. Bracket parameters must be named, as `TypeParamDecl` requires.

```go
func[A Type](xs List[A]) Nat
```

**Instance parameters.** If a bracket parameter's type is an interface type (a type class, §6.7.4), the parameter is *instance-implicit*. Its argument is found by instance resolution, not by unification. Following Go's type constraints, the shorthand `[M Monoid]` stands for `[M T, _ Monoid[M]]`, where `T` is the type of `Monoid`'s parameter:

```go
func[M Monoid](xs List[M]) M        // = func[M Type, _ Monoid[M]](xs List[M]) M
```

**No auto-bound implicits.** Every variable must be declared, either as a parameter or by a package-level `var` declaration (§6.4). Writing `List[A]` with an undeclared `A` is an error, not an implicit declaration of `A`. This follows Go's explicitness, and it prevents a typo from silently becoming a new variable.

The result `Expr` of a function type extends as far to the right as possible: `func(n Nat) n + 0 == n` is the type `func(n Nat) (n + 0 == n)`.

### 5.4 Quantifiers

```
QuantExpr = "forall" Signature Expr | "exists" Parameters Expr .
```

`forall` is a synonym for `func` that reads better in propositions. `exists` builds the existential `Exists`. Several parameters nest:

```go
forall(n Nat) n + 0 == n                     // = func(n Nat) n + 0 == n
forall[A Type](xs List[A]) xs.append(Nil) == xs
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

**Application** uses Go's call syntax: `f(a, b)`. Because functions are curried, `f(a, b)` is `f(a)(b)`, and *partial application* is allowed: if `add` has type `Nat -> Nat -> Nat`, then `add(1)` has type `Nat -> Nat`. An empty argument list does nothing: `f()` is `f`. So a constant may be written with or without `()`, as in `Nil` or `Nil()`.

**Implicit arguments.** When a function with implicit parameters is used, arguments for those parameters are inserted and inferred automatically. To give them explicitly, write them in brackets before the ordinary arguments, as in Go's generic instantiation. Bracket arguments are positional or keyed, as in Go's composite literals, and one bracket list may not mix the two:
- **Positional.** Positional arguments are matched in order to the implicit parameters, skipping level parameters. `_` leaves a position to inference. Trailing implicit parameters may be left out.
- **Keyed.** A keyed argument `name: e` names an implicit parameter, a level parameter, or a named instance parameter. Any implicit parameter that is not named is inferred. For a level parameter, `e` is a level (§5.2).

```go
length[Nat](xs)
Cons[_](x, xs)          // same as Cons(x, xs)
fold[B: Nat](f, z, xs)  // give only the parameter B
ULift[v: 2](A)          // explicit universe level
```

As in Go, `e[…]` after an expression is parsed as one syntactic form. The elaborator decides between two meanings. If `e` has implicit parameters, it is explicit instantiation. Otherwise it is index notation: `c[i]` is `Index.index(c, i)`, through an instance of `Index[C, I, E]` for the types `C` of `c` and `I` of `i`, which determines the type `E` of the result.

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

**Meaning.** The logical operators are built in. The arithmetic, comparison, and bitwise operators go through the interfaces of the prelude (§6.13): `a + b` is `Add.add(a, b)`, with the `Add[A]` instance of the operands' type `A`. On `Nat`, they elaborate directly to the kernel's functions, as `Nat.Add(a, b)` and `Nat.Ble(a, b) == true`, so that proofs and unification see them as before; the prelude's `Nat` instances are defined as those functions, so the two are definitionally equal. The bitwise operators have instances for `Bool` only. An operator on a type without an instance is an error that names the missing instance.

| Syntax | Meaning |
|---|---|
| `a == b` | `Eq(a, b)`, a proposition |
| `a != b` | `!(a == b)` |
| `A && B`, `A \|\| B`, `!A` | `And[A, B]`, `Or[A, B]`, `Not(A)`; always propositions |
| `A -> B` | `func(A) B` |
| `A <-> B` | `Iff[A, B]` |
| `a < b`, `a <= b` | the less-than and less-or-equal interfaces |
| `a > b`, `a >= b` | `b < a`, `b <= a` |
| `a + b`, `a - b`, `a * b`, `a / b`, `a % b`, `a ^ b`, `-a` | the arithmetic interfaces |
| `a & b`, `a \| b`, `a ~ b`, `a << b`, `a >> b`, `~a` | the bitwise interfaces: and, or, exclusive or, shifts, complement (reserved for library use) |

Unlike in Go, `==` produces a proposition, not a `Bool`. `if` accepts a decidable proposition (§5.11), so `if x == y { … }` works as expected.

**Operand types.** The two operands of `==`, `!=`, `<`, `<=`, `>`, `>=`, and the arithmetic operators must have the same type. Each operand supplies the expected type of the other:
- the left operand is elaborated first, and its type is the expected type of the right operand;
- if the left operand cannot be elaborated without an expected type, as with an unqualified constructor, the right operand is elaborated first.

So `xs.append(Nil) == Cons(h, t)` needs no qualification, but `Cons(h, t) == Cons(h, t)` needs one: `List.Cons(h, t) == Cons(h, t)`.

**Logical operators build propositions.** Like `==`, the operators `&&`, `||`, and `!` always build propositions. Their operands must be propositions, and they are never overloaded on `Bool`:
- **Booleans as operands.** A `Bool` operand `b` is converted to the proposition `b == true`, so `even(n) && x < y` is a proposition whichever way round it is written.
- **Boolean operations.** These are ordinary functions of the standard library: `and(a, b)`, `or(a, b)`, and `not(a)`.
- **Decidability.** `decide(P)` turns a decidable proposition into a `Bool`.

This keeps the type of an expression independent of the order of its operands, and a displayed goal `a && b` always means `And`. Go code such as `if a && b { … }` still reads the same, because `if` decides the proposition.

### 5.8 Literals

```
Literal = int_lit | char_lit | string_lit .
```

An integer literal elaborates to its value at the expected type: a `Nat` literal at `Nat`, and otherwise `OfNat.ofNat(n)`, through the type's `OfNat` instance. Without an expected type, it is a `Nat`. An arithmetic expression made only of literals takes the expected type for its operands, so `-2` and `2 + 3` at `Int` are integers. Character and string literals have the standard library types `Char` and `String`.

### 5.9 Composite literals

A composite literal builds a value of a single-constructor inductive type. Structures (§6.7.3) are the common case, but the same syntax builds `And`, `Exists`, and similar types. As in Go, the elements are positional or keyed by field name. Keys name the constructor's parameters:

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

Destructuring is a `switch` with one case (§5.11). In proofs it follows the elimination rules of §8.4: an existential can be taken apart only when the block's value is itself a proof.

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
case Zero:    m
case Succ(k): Succ(add(m, k))
}

switch xs, ys {                 // several values at once
case Nil, _:                  ys
case _, Nil:                  xs
case Cons(x, xs'), Cons(y, ys'):  …
}
```

```
SwitchExpr  = "switch" ExprList "{" { CaseClause } "}" .
CaseClause  = ( "case" PatternAlts | "default" ) ":" BlockBody .
PatternAlts = PatternList { "|" PatternList } .
PatternList = Pattern { "," Pattern } .
Pattern     = SimplePattern [ "+" int_lit ] .
SimplePattern = "_" | Literal | PatternName [ PatternArgs ] [ "(" [ PatternList [ "," ] ] ")" ]
              | "{" [ PatternList [ "," ] ] "}" | "(" Pattern ")" .
PatternName = identifier { "." identifier } .
PatternArgs = "[" PatternArg { "," PatternArg } [ "," ] "]" .
PatternArg  = [ identifier ":" ] Pattern .
```

- **Commas separate scrutinees.** In a switch over several values, each case has one pattern per value, separated by commas. *Unlike* Go's `case a, b:`, a comma does not mean "a or b". Alternatives are written with `|`: `case Zero | Succ(Zero): …`. Each alternative must bind the same names with the same types.
- **Patterns.**
  - A pattern name that resolves to a constructor is a constructor pattern, as in `Zero`, `Nil`, or `Vec.Nil`. Any other unqualified name is a variable.
  - `_` matches anything.
  - Constructor patterns nest: `Cons(x, Cons(y, _))`.
  - `{p, q}` matches a single-constructor value, as an anonymous constructor does.
  - Literals match by equality.
  - `p + k` matches a natural number at least `k`, binding `p` to the remainder: `case n + 1:`.
- **Implicit constructor parameters.** A constructor's implicit parameters, such as the index `n` of `Vec.Cons` (§6.7.2), are not written in patterns. They can be bound explicitly with brackets: `Cons[k](x, t)`.
- **Case bodies.** `default:` matches everything, like `case _, …, _:`. A case body is a block body, without braces, running up to the next `case` or the closing `}`.
- **Order and coverage.** Cases are tried in order. A switch must cover every value: a missing case is reported with a value it misses, as in `missing case Succ(_), 0`, with natural numbers as numerals. A case that can never match is an error. Go's `fallthrough` is not supported. Recursion is defined in §6.9.
- **Refinement.** A scrutinee that is a local variable is replaced by each case's pattern in the expected type. Locals whose types depend on it are generalized: they are replaced as well. References to the variable in the case body are not replaced: to use the pattern, name it in the pattern. A scrutinee that is not a variable is matched as a value.
- **Inductive families.** The indices of a scrutinee's type that are distinct local variables are generalized like the scrutinee. For the other indices, each case solves the equations between its constructor's indices and the scrutinee's:
  - equations between equal terms are dropped;
  - different constructors make the case impossible, and it needs no clause;
  - equal constructors give equations between their arguments;
  - a local variable on one side is replaced by the other side.

  An equation of another form is an error that names it. If the result type depends on the scrutinee, every index gets an equation, and so does the scrutinee itself: a heterogeneous one, `HEq(c(…), v)`, since the constructor and the scrutinee have types with different indices. It is solved last, when the index equations have made the types agree, as an `Eq`, by replacing the scrutinee with the constructor. So `switch v { case Cons(x, t): … }` on `v Vec[A](n + 1)` may prove `v == Vec.Cons(v.head(), v.tail())`.
- **Determined pattern variables.** A pattern variable that the types determine, such as the second index of `Lex.Right` (§6.13), names the value they determine. Implicit constructor fields that are not written are determined the same way, or matched as wildcards.
- **No cases.** A `switch` with no cases on a value whose type's indices rule out every constructor, such as a proof of `Even(1)`, proves anything.
- **Compilation.** Patterns compile to a tree of `T.CasesOn` (§8.4). Literal patterns and `p + k` compile to constructors: natural number literals to successors, characters to `Char.OfNat`, and strings to `String.Mk` of a list.

### 5.12 Header contexts

In some positions a `{` must start the block that follows, not continue the expression. These are the *header contexts*:
- the result type of a `func` or `theorem` declaration (§6.5, §6.6);
- the measure of a `decreasing` clause (§6.9);
- the universe of an `inductive`, `struct`, or `interface` type (§6.7);
- the type in an `instance` declaration (§6.8);
- the result type of a function literal;
- the condition of `if`;
- the scrutinees of `switch`;
- the scrutinee of the `cases` tactic (§7.5).

Within a header context, at the outermost level of parentheses, composite literals and function literals are not recognized. In particular, `func(…) R` there is always a function type. This is Go's rule for `if` and `switch` headers, extended to result types because types and expressions share one syntax. To use such a literal in a header, parenthesize it:

```go
theorem t(n Nat) add(n, Zero) == n { … }          // "n {" does not start a composite literal
if p == (Point{0, 0}) { … } else { … }
```

### 5.13 Proof expressions and `sorry`

`proof { … }` is an expression. It has the type expected at its position, and the tactics inside (§7) construct its value. `sorry` is an expression of any type that stands for a missing proof or term. A declaration that uses `sorry` is accepted with a warning, and it cannot be relied on (§8.7).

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
Operand     = Literal | identifier | "sorry" | Universe
            | "(" Expr ")" | LiteralValue | FuncLit
            | IfExpr | SwitchExpr | ProofExpr .
Selector    = "." identifier .
ProofExpr   = "proof" TacticBlock .                  /* §7 */
```

The productions `Universe`, `Level`, `FuncType`, `Signature`, `QuantExpr`, `FuncLit`, `Arguments`, `TypeArgs`, `LiteralValue`, `Block`, `IfExpr`, and `SwitchExpr` are given in §5.2–§5.11.

## 6. Declarations

A package consists of top-level declarations. Each one adds names to the package. The kernel checks every declaration before it is added to the environment (§8).

### 6.1 Packages and source files

```
SourceFile    = PackageClause ";" { ImportDecl ";" } { TopLevelDecl ";" } .
PackageClause = "package" identifier .
ImportDecl    = "import" ( ImportSpec | "(" { ImportSpec ";" } ")" ) .
ImportSpec    = [ identifier | "." ] ImportPath .
ImportPath    = string_lit .
TopLevelDecl  = { Attribute [ ";" ] } Declaration | Directive .
Declaration   = VarDecl | FuncDecl | TheoremDecl | AxiomDecl | TypeDecl | InstanceDecl .
```

Packages and imports work as in Go:
- **Packages.** A package is a directory of `.gp` files that all have the same package clause. By convention, package names are lowercase.
- **Import paths.** An import path is a string such as `"std/list"`. Paths starting with `std/` name the standard library, which the checker carries with it. Other paths name packages of the current module.
- **Modules.** As in Go, a *module* is a directory tree with a file `goproof.mod` at its root. The file holds one line, `module <path>`, which may be followed by `//` comments; the path must not start with `std`. The import path of a package of the module is the module path followed by the package's directory relative to the root: in module `example.com/proofs`, the directory `algebra/group` holds the package `"example.com/proofs/algebra/group"`. The module of a directory is that of the nearest `goproof.mod` in it or above it. There are no versions, and nothing is downloaded. Outside a module, a package may import only the standard library, and its import path is its name.
- **Order.** The packages of a check are checked after the packages they import. Every package sees the prelude, `std/prelude`, which cannot be imported (§6.13).
- **Import names.** An import declares the package name in the file's scope, or the given alias: `import l "std/list"`. With `.` instead of a name, every exported name of the package is declared in the file's scope directly, unqualified. Go discourages this form, but opening a namespace is routine in mathematics.
- **Imports only for instances.** With `_` as the name, the package is imported only for its instances (§6.8).
- **Errors.** Import cycles are errors, reported at the import that closes the cycle, as are an unused import and an import of a package that does not exist.

**Checking.** `goproof check` checks packages: a directory, every package in a tree with `dir/...`, as `goproof check ./...`, or files named on the command line, which form one package. The packages they import are checked first, in the same environment, and only the packages named print the output of their directives. A package of the standard library on disk, as `goproof check std/...`, imports the standard library on disk too; otherwise the checker's own copy is used.

**The cache.** A package that checks without any diagnostic is cached, in `$GOPROOFCACHE` or else `goproof` in the user's cache directory. Its entry holds the kernel declarations it added, the elaborator's names and namespaces for it, and the output of its directives, under a key that hashes its files and the keys of its imports. A later check that finds the key adds the declarations through the kernel again, which checks them (§8), so the cache is not trusted: an entry that does not check, or does not decode, is ignored, and the package is elaborated again. `-cache=false` turns the cache off.

### 6.2 Scope and declaration order

As in Go, the top-level names of all files of a package form one *package block*. Imports are scoped to their file. A name may be declared only once in the package block. There is no overloading.

**Order does not matter.** A top-level declaration may refer to any other declaration of the package, before or after it, and in any file. The only exception is `var` declarations (§6.4), which apply only to the declarations after them in the same file.

The checker orders declarations by their dependencies, counting references in signatures and in bodies. A variable (§6.4) counts as a declaration, whose references are those of its type. A method call `x.f` refers to the method `f` of `x`'s type when that type is written in the source, because `x` is a parameter, receiver, or variable with a type whose head names a type. Otherwise it refers to every method named `f` in the package. It checks them group by group, where a group is a set of declarations that refer to each other, directly or indirectly. Within a group, all signatures are checked before any body, just as Go checks package-level declarations. A group of more than one declaration, or a declaration that refers to itself, is *recursive*:
- **Functions and theorems** in a recursive group are mutually recursive. They must terminate (§6.9).
- **Type declarations** in a recursive group are mutually inductive (§6.7.2).
- **Mixed groups.** A group that mixes type declarations with functions or theorems is an error, as is a group that contains an axiom or an instance.

Local names (parameters, local definitions, and pattern variables) may shadow outer names, as in Go.

### 6.3 Exported names

Goproof uses Go's rule. A name is *exported* if its first character is an uppercase letter, meaning Unicode General Category Lu or Lt.
- **Examples.** `Add`, `AddComm`, `Δ`, `ℕ`, and `𝔸` are exported. `add`, `addComm`, `α`, `𝔤`, and `_x` are not.
- **Scope of the rule.** It applies to package-level declarations and also to constructors, fields, interface members, and methods.
- **Access.** Another package can use only exported names, either qualified (`nat.Add`) or through a dot import.
- **Unexported names in signatures.** As in Go, an exported declaration may mention unexported names in its signature or body. Importing packages can use the declaration but cannot name those parts. The kernel sees everything, so definitions still unfold across packages.

### 6.4 Variable declarations

A package-level `var` declaration declares *variables*. A variable is shared by the declarations that follow it, so related theorems need not repeat the same parameters. This plays the role of Lean's `variable` command, and replaces auto-bound implicits.

```go
var [A Type]
var xs, ys List[A]

theorem appendNil() xs.append(Nil) == xs { … }
// is the same as:
theorem appendNil[A Type](xs List[A]) xs.append(Nil) == xs { … }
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
- **Type declarations.** For a type declaration, the whole declaration counts as its signature: the aliased type, or the header and the constructors. Its included variables become the first parameters of the type, and so of its constructors.
- **Body-only use is an error.** Mentioning a variable only in a declaration's body, not in its signature, is an error. So a theorem's statement never depends on how it is proved. To use such a variable, mention it in the signature.
- **No initializer.** At package level, `var` has no `= e` part. A local `var x T = e` inside a block (§5.10) is a different construct: a local definition.
- **No shadowing.** A declaration's own parameter may not have the name of a variable in scope.

### 6.5 Function declarations

A function declaration defines a constant by a term. Within its type, the constant unfolds to its body (δ-reduction, §8.3).

```go
func add(m, n Nat) Nat {
    switch n {
    case Zero:    m
    case Succ(k): Succ(add(m, k))
    }
}

func two() Nat { 2 }        // no parameters: write two or two()
```

```
FuncDecl = "func" [ Receiver ] identifier Signature Expr [ Decreasing ] Block .
Receiver = "(" identifier Expr ")" .
```

- **Result type.** It is required, and it is a header context (§5.12). As in Go, the parameter list `()` is required even when empty.
- **Body.** It is a block (§5.10), and its value is the definition.
- **Propositions.** If the result type is a proposition (its type is `Prop`), the declaration must be a `theorem`, not a `func`. A function *returning* `Prop`, such as `func Even(n Nat) Prop`, is fine.

**Methods.** A receiver makes the function a method, as in Go:

```go
func (xs List[A]) length() Nat { … }

xs.length()             // method call
List.length(xs)         // method expression, as in Go
```

- **Receiver type parameters.** As in Go, identifiers that appear as bracket arguments of the receiver type and are not otherwise in scope become implicit parameters, before the method's own bracket parameters. Their types are inferred from the receiver type. Above, `A` becomes `[A Type]` if `List` takes `[A Type]`. If the type parameter is universe-polymorphic, as `[A Type(u)]`, its level must be determined like any other (§5.2), for example by declaring `var [u Level]` and `var [A Type(u)]`. This is the only place where a name is bound without being declared.
- **Receiver argument.** The receiver becomes the first explicit parameter. The method lives in the namespace of the receiver type's head constant, after unfolding type aliases (§6.7.1). So `x.f` (§5.1) finds it.
- **Methods on other packages' types.** *Unlike* Go, a method may be declared for a type of another package, for example lemmas about `Nat` in a package other than `nat`. Such a method is visible only in packages that import the declaring package. Two visible methods with the same name on the same type make `x.f` ambiguous, which is an error. Then use the qualified form `pkg.T.f`.

### 6.6 Theorems and axioms

```go
theorem AddZero(n Nat) add(n, Zero) == n {
    rfl
}

theorem ZeroAdd(n Nat) add(Zero, n) == n {
    induction n {
    case Zero:        rfl
    case Succ(k, ih): simp add; rewrite ih
    }
}
```

```
TheoremDecl = "theorem" [ Receiver ] identifier Signature Expr [ Decreasing ] TacticBlock .
TacticBlock = "{" TacticSeq "}" .                   /* §7 */
AxiomDecl   = "axiom" identifier Signature Expr .
```

**Theorems.**
- **Statement.** The result type is the theorem's *statement*. It must be a proposition.
- **Body.** The body is a tactic block (§7), not a term block, so there is no extra `proof { }` around it. A proof term is given with the `exact` tactic: `{ exact Eq.Symm(h) }`.
- **Opacity.** A theorem is opaque. Once its proof has been checked, only the statement matters, by proof irrelevance, and the proof is not unfolded. The one exception is computation with well-founded recursion (§8.3).
- **Receivers and recursion.** Theorems may have receivers, as methods do. A recursive theorem is a proof by induction and must terminate (§6.9).

```go
var [A Type]
var [a, b A]

theorem (h a == b) Symm() b == a { … }    // h.Symm() proves b == a
```

**`sorry`.** A declaration whose body uses `sorry` is accepted with a warning. It is marked as incomplete, and so is everything that depends on it (`#axioms`, §6.11).

**Axioms.** An axiom declares a constant with a type and no body, so the kernel takes it on trust. Unlike a theorem, its type may be any type, not only a proposition. An example is `classical.Choice`, which produces a value. Every axiom a declaration depends on is recorded and can be listed with `#axioms`. The standard axioms of the standard library are described in §8.7.

### 6.7 Type declarations

```
TypeDecl = "type" identifier [ TypeParams ] TypeSpec .
TypeSpec = "=" Expr | InductiveType | StructType | InterfaceType .
```

The bracket parameters of a type declaration are its *parameters*. They are fixed for the whole declaration, and are given in brackets wherever the type is used: `List[Nat]`, `Vec[A](n)`. Unlike Go, there is no "defined type" form `type T U`. Use a `struct` to make a new type distinct from an existing one.

#### 6.7.1 Type aliases

`type T[P] = E` defines `T` as a transparent abbreviation for `E`. Uses of `T` unfold to `E`:

```go
type Set[A Type] = func(A) Prop
type Rel[A Type] = func(A, A) Prop
```

#### 6.7.2 Inductive types

An inductive type is given by its constructors:

```go
type Nat inductive {
    Zero
    Succ(n Nat)
}

type List[A Type] inductive {
    Nil
    Cons(head A, tail List[A])
}

type Vec[A Type] inductive(n Nat) {
    Nil                      : Vec[A](0)
    Cons(x A, xs Vec[A](n))  : Vec[A](n + 1)
}

type Even inductive(n Nat) Prop {
    Zero                     : Even(0)
    Step(h Even(n))          : Even(n + 2)
}
```

```
InductiveType = "inductive" [ Parameters ] [ Expr ] "{" { CtorDecl ";" } "}" .
CtorDecl      = identifier [ TypeParams ] [ Parameters ] [ ":" Expr ] .
```

- **Indices.** The parameters in parentheses after `inductive` are the type's *indices*. Unlike parameters, indices may vary from constructor to constructor. `Vec` has type `func[A Type](n Nat) Type`.
- **Result universe.** The optional expression before `{` is the type's universe, and it is a header context. If it is omitted, it is the smallest universe, at least `Type`, that can hold the fields of the constructors: `List[A Type(u)]` is in `Type(u)`, and `Box[A Sort(u)]` with a field of type `A` is in `Sort(max(1, u))`. A type is in `Prop` only if `Prop` is written, as in `Even`.
- **Constructors.**
  - **Parameters and fields.** Each constructor gets the type's parameters as implicit parameters. Its own parameters are its *fields*, and their names serve as keys in composite literals and as projections (§5.9).
  - **Result type.** The `: T…` part gives the constructor's result. It is required when the type has indices, and otherwise defaults to the type applied to its parameters.
  - **Index names.** The index names of the header are in scope in constructor signatures. A constructor that mentions one gets it as an implicit parameter, as with `var` (§6.4). Above, `Vec.Cons` gets `[n Nat]`. A constructor may also declare implicit parameters of its own in brackets.
- **Namespace.** Constructors live in the type's namespace, as in `Nat.Zero`, `Vec.Nil`, and `Even.Zero`. So different types in one package may use the same constructor names. Where the expected type is known, the constructor may be written unqualified (§5.1). This covers patterns and arguments: `add(m, Succ(k))`.
- **Positivity.** The type may occur in the fields of its own constructors only *strictly positively*, never to the left of an arrow (§8.4).
- **Nested occurrences.** The types of a group may occur as arguments of another inductive type in their constructors, as in `Node(label A, children List[Tree[A]])`. The elaborator translates such a *nested* group into a mutual one, so the kernel stays unchanged:
  - **Auxiliary types.** Each distinct nested occurrence becomes an auxiliary type of the group: a copy of the occurring type, specialized to its arguments, with the group's parameters and the occurring type's indices. Its constructors have the original names. It is named after the occurring type in the namespace of the group's first type, with a number if that name is taken: `Tree.List`, `LTree.List2`. The fields of the constructors have the auxiliary types, not the occurrences: `Tree.Node`'s `children` is a `Tree.List[A]`. Messages print an auxiliary type as the occurrence it stands for, `List[Tree[A]]`.
  - **Use.** Unqualified constructors resolve through the auxiliary type as for any type, so `Node(1, Cons(t, Nil))` and `case Node(_, Cons(t, r)):` work. Recursion over the group is mutual structural recursion (§6.9).
  - **Conversions.** For an occurrence of `T`, the auxiliary type `X` has `X.ToT` and `X.OfT`, which convert to and from the occurrence, and the theorems `X.ToTOfT`, `X.ToT(X.OfT(x)) == x`, and `X.OfTToT`, `X.OfT(X.ToT(x)) == x`: `Tree.List.ToList`, `Tree.List.OfList`, `Tree.List.ToListOfList`, `Tree.List.OfListToList`. They are not generated where a constructor's field types depend on earlier fields, or where a field is a function into the group.
  - **Methods.** An auxiliary type may be a receiver type, as in `func (cs Tree.List[A]) size() Nat`, which may be mutually recursive with `Tree.size`. The receiver names the auxiliary type before its group is checked; it is an error if the group has no such auxiliary type, or if the method is named like one of its constructors or derived constants.
  - **Limits.** An occurrence may mention only the group's parameters, not a bound variable. The group's types may not be in an index of the occurring type, nor may an occurrence be in an index of the group's types. The occurring type must eliminate into every universe, not only into `Prop`. Each limit is an error that names the occurrence.
- **Mutual inductive types.** Type declarations that refer to each other form a recursive group (§6.2), and are checked together:
  - They must have the same parameters, but their indices may differ.
  - They must all be in the same universe.
  - Positivity applies to occurrences of every type of the group.
  - Each type's eliminator covers the whole group, so functions over such types are usually mutually recursive (§6.9).

```go
type Tree[A Type] inductive {
    Node(label A, children Forest[A])
}

type Forest[A Type] inductive {
    Nil
    Cons(t Tree[A], rest Forest[A])
}
```
- **Eliminators.** Declaring an inductive type also declares its eliminator `Rec` (§8.4) and the constants derived from it: `CasesOn`, `Below`, `BRecOn`, `NoConfusionType`, and `NoConfusion`. A type in `Prop`, or one that can only be eliminated into `Prop`, gets only `CasesOn`. All six names are reserved in every type's namespace, so no constructor or method may use them. `switch` and recursion are compiled to these constants.

#### 6.7.3 Structures

A struct is an inductive type with exactly one constructor and no indices, written as in Go. Fields may depend on earlier fields, and fields of propositional type hold proofs:

```go
type Point struct {
    x, y Int
}

type Pos struct {
    n Nat
    h n > 0                  // proof field
}

type Sigma[A Type, B func(A) Type] struct {
    fst A
    snd B(fst)               // dependent field
}

type And[a, b Prop] struct Prop {
    left  a
    right b
}
```

```
StructType    = "struct" [ Expr ] "{" { FieldDecl ";" } "}" .
FieldDecl     = IdentifierList Expr | EmbeddedField .
EmbeddedField = PatternName [ TypeArgs ] { TypeArgs | "." identifier } .
```

- **Construction and access.** Values are built with composite literals: `Point{x: 1, y: 2}`, or `{1, 2}` when the type is known. Fields are accessed with selectors: `p.x`. The constructor has no source name. Internally it is `T.Mk`.
- **Universe.** It is given and inferred as for inductive types. A struct is in `Prop` only if `Prop` is written.
- **Embedding.** As in Go, a field given only by its type is *embedded*. This is how a structure extends another:
  - The embedded value is a field named after the type.
  - Its fields are *promoted*, meaning accessible directly. With `type Monoid[M Type] struct { Semigroup[M]; one M }`, `m.mul` is `m.Semigroup.mul`.
  - In composite literals, the embedded value is given under its type name: `Monoid[Nat]{Semigroup: s, one: 0}`.

**Common ancestors are merged.** Unlike in Go, a structure reached through several embedding paths is stored only once. This is the usual shape of an algebraic hierarchy:

```go
type CommMonoid[M Type] struct {
    Monoid[M]                // embeds Semigroup[M]
    CommSemigroup[M]         // also embeds Semigroup[M]: merged, not duplicated
}
```

- **Same ancestor.** Two embedded structures count as the same ancestor if they are the same type applied to the same arguments. Above, both are `Semigroup[M]`.
- **Storage.** Embedded fields are laid out in declaration order. The first embedded field that contains an ancestor stores it, here `Monoid[M]`. A later embedded field that overlaps an earlier one is not stored as a whole, here `CommSemigroup[M]`. Only its remaining fields are stored, such as the commutativity law.
- **Selectors.**
  - **Merged parent.** `x.CommSemigroup` still works. It is a function that rebuilds the `CommSemigroup[M]` value from the fields of `x`.
  - **Shared fields.** A promoted field of the common ancestor, such as `x.mul`, is unambiguous because there is only one copy.
- **Composite literals.** A merged parent such as `CommSemigroup` cannot be given as a whole value, because its shared part is already given. Instead, its remaining fields are given by their own names: `CommMonoid[Nat]{Monoid: m, mulComm: proof { … }}`.
- **Name clashes.** Two *different* structures may not contribute fields with the same name. That is an error at the declaration, not only when the field is used.

#### 6.7.4 Interfaces

An interface is a *type class*: a structure whose values, the *instances*, are found automatically by instance resolution (§6.8). Members are written as Go interface methods. Unlike in Go, members may also be constants and laws, and laws are proof members:

```go
type Monoid[M Type] interface {
    Semigroup[M]                     // embedded: provides mul
    one M
    mulOne(a M) mul(a, one) == a
    oneMul(a M) mul(one, a) == a
}
```

```
InterfaceType = "interface" [ Expr ] "{" { MemberDecl ";" } "}" .
MemberDecl    = identifier Signature Expr | IdentifierList Expr | EmbeddedField .
```

- **Members.** A member `m(params) R` is a field `m` of type `func(params) R`. A member `m T` is a field of type `T`. An identifier directly followed by `(`, or by a bracketed list and then `(`, always starts the first form. So a member whose type starts with a parenthesis must be written with `func`, as in `f func(A) B`. Members may mention earlier members, and members of embedded interfaces.
- **Use.** Each member `m` of interface `I` is a package-level name of the declaring package. It is also available as `I.m`. Its arguments are the interface's parameters, which are implicit, and the instance, which is instance-implicit. `mul(a, b)` stands for `Semigroup.mul[M][inst](a, b)`, with `inst` found by instance resolution. Two interfaces in one package may not declare members with the same name. A member reached through embedding is the same member, so it does not clash.
- **Embedding.** Embedding works as for structures, including the merging of common ancestors. An instance of an interface also provides instances of the interfaces it embeds, so a `Monoid[M]` instance yields a `Semigroup[M]` instance. A `CommMonoid[M]` instance yields a single `Semigroup[M]` instance, whichever path it is reached by. So instance resolution is coherent: both paths give the same `mul`, definitionally.
- **Constraints.** Interfaces are used as constraints in bracket parameters: `[M Monoid]` (§5.3).

### 6.8 Instances

Unlike in Go, a type does not satisfy an interface implicitly by having the right methods. An instance is declared explicitly, because the laws need proofs and resolution must not depend on method sets that are scattered across packages:

```go
instance NatAddMonoid Monoid[Nat] {
    Semigroup: NatAddSemigroup,
    one:       0,
    mulOne:    proof { … },
    oneMul:    proof { … },
}

instance ListMonoid[A Type] Monoid[List[A]] { … }
```

```
InstanceDecl = "instance" identifier [ TypeParams ] Expr LiteralValue .
```

- **Instance type.** The expression after the optional name and bracket parameters is the instance's type. It must be an interface applied to arguments, and it is a header context. The literal gives the members, as in a composite literal of that type.
- **Classes with several constructors.** An inductive type marked `@class` (§6.10) is a class too, though not a structure. The literal of its instance has one element, the instance's value: `instance NatDecEq[n, m Nat] Decidable[n == m] { DecOfBool(…)(…) }`.
- **Name.** The name is required. Without it, `instance X[A] …` could be an instance named `X` with parameter `A`, or an unnamed instance of type `X[A]`. An instance can also be used directly by its name, for example as a keyed bracket argument (§5.6).
- **Parameters.** An instance has bracket parameters only. Instance parameters among them, as in `[A Monoid]`, are resolved recursively.
- **Candidates.** The candidates for resolution are the instances of the current package and of all packages it imports, directly or indirectly. The instances of the current package are checked before the declarations that they do not depend on, so a declaration may use an instance declared after it.
- **Derived instances.** Instances obtained by projection through embedding (§6.7.4) are candidates too.

**Search.** Resolution is a depth-first search with backtracking. The instance parameters of a candidate, such as `[m Monoid[A]]` of `ListMonoid`, are resolved recursively, to a depth of 32; a deeper search is an error. Instance parameters in scope come before declared instances.

**Order of candidates.** When several candidates match, the first one in the following order is used. The order never depends on the position of declarations (§6.2):

1. **Priority.** Set with the attribute `@priority(n)` (§6.10). The higher number comes first, and the default is `100`.
2. **Specificity.** An instance whose type is a strict special case of another's comes first. So `Monoid[List[Nat]]` comes before `[A Monoid] Monoid[List[A]]`.
3. **Downstream first.** An instance of the current package comes before one from an imported package. An instance of a package comes before one from a package it imports, directly or indirectly. So a library can override the instances of the libraries it builds on.
4. **Declared before derived.** A declared instance comes before one obtained through embedding.

**Ambiguity.** Some candidates are still not ordered by these rules: same priority, neither more specific, neither package downstream of the other.
- **In the same package.** If two *declared* instances of one package overlap in this way, meaning their types can match the same goal, that is an error at the later declaration. Derived instances are not checked: for example, two `Semigroup[Nat]` instances derived from a `Monoid[Nat]` and a `CommMonoid[Nat]` instance are definitionally the same. It is checked once per package. Remove one of them, or give one a different `@priority`.
- **In unrelated packages.** For instances from unrelated packages, the error is reported where resolution happens, and the message names both instances. To resolve it, declare an instance in the current package that refers to the intended one, which then comes first by rule 3. Alternatively, pass the instance explicitly as a keyed bracket argument (§5.6), if the instance parameter is named.

Choosing an instance never affects soundness. Instances that match the same goal are normally definitionally equal, and when they are not, the result is a type error, never a false theorem.

### 6.9 Recursion and termination

Every function and theorem must terminate. There are no partial functions. A recursive declaration is accepted in one of two ways.

**Structural recursion.** This is the default. Every recursive call must pass, for some parameter, a value that is structurally smaller: a variable bound by a constructor pattern when matching on that parameter, possibly through several levels. This includes the remainder `p` of a pattern `p + k` (§5.11), and the variables named by `cases` and `induction` clauses (§7.5) in recursive theorems. `add` above recurses structurally on `n`.
- **Which parameter.** The checker tries each parameter in turn, and reports the parameters it tried. The parameter must be of an inductive type whose indices are other parameters. The leading parameters that every call passes unchanged are *fixed*. They cannot be the one that decreases, and the parameters of its type may mention only them.
- **Smaller values.** An argument counts as smaller if it is definitionally equal to such a variable. So in `case k + 2:`, both `f(k)` and `f(k + 1)` recurse on smaller values.
- **Compilation.** The definition is compiled through `T.BRecOn` (§8.4).
- **Recursion on proofs.** An inductive predicate has no `BRecOn`: its `Below` would be a proposition computed by recursion on a proof, which needs elimination into `Type`. A theorem may still recurse on a proof of a predicate, or of a mutual group of them, through `T.Rec` directly: each case of its `switch` on the proof becomes a minor premise, and a recursive call on a recursive field of the case becomes that field's induction hypothesis. So only these immediate subproofs may be recursed on: a call on a deeper one, as `a` in `case Node(Node(a, _), _)`, is an error. Two theorems of a group may not recurse on proofs of the same type.
- **Mutual groups.** In a mutual group, every member recurses on a type of the same inductive group, and the members share their universe levels.

**Well-founded recursion.** A `decreasing` clause after the result type gives a *measure*: an expression over the parameters whose type has a well-founded order: `Nat`, pairs of measures, or a type with an instance of `WellFoundedRelation`, whose relation and proof of well-foundedness give the order. Lexicographic orders are written as an anonymous constructor. As a measure, `{a, b, …}` needs no expected type: it denotes nested pairs (`Prod`), ordered lexicographically. Since the measure is a header context (§5.12), the constructor must be parenthesized: `decreasing ({m, n})`. Every recursive call must make the measure smaller:

```go
func gcd(a, b Nat) Nat decreasing b {
    if h := b == 0 { a } else { gcd(b, a % b) }
}
```

```
Decreasing = "decreasing" Expr [ ProofExpr ] .
```

- **Measures.** A measure is a natural number, ordered by `<`, a tuple of measures, ordered lexicographically, or a value of a type with a `WellFoundedRelation` instance, ordered by its relation. The first two are the instances `NatWfRel` and `ProdWfRel` of the prelude, used directly.
- **Proof obligations.** Each recursive call produces an obligation: the measure of the arguments is smaller than the measure of the parameters. The hypotheses in scope at the call are available. These include `h` from `if h := …`, and hypotheses about a scrutinee, which a `switch` has refined (§5.11). Above, the obligation is `a % b < b`, with `h` proving `!(b == 0)`.
- **Discharging obligations.** Obligations are discharged by a default tactic, or by the `proof { … }` after the measure, which is run on each obligation.
  - **The default tactic.** It uses the hypotheses in scope, `omega`, and the prelude's lemmas about `/` and `%`. So it proves, for example, `a % b < b` from `!(b == 0)`, which `omega` alone cannot. It tries, in order:
    - a hypothesis;
    - a goal that computes to true;
    - `n < n + 1`, and `a < b + 1` from `a < b`;
    - the constructors of the lexicographic order;
    - `omega`, with the hypotheses in scope, and with `x % y < y` (`ModLt`) for each remainder by a variable `y` that `omega` proves positive.
  - **Proofs as theorems.** A large proof of an obligation becomes an auxiliary theorem, `f._decreasing1`, …, so that evaluation does not copy it at each step.
  - **An explicit proof.** The `proof { … }` is elaborated at each call, against that call's obligation.
- **Compilation.** The definition is compiled through `WellFounded.Fix`, with its parameters packed in nested `PSigma`s and ordered by the inverse image of the measure's order (§8.6).
- **Header context.** The measure is a header context.
- **Mutual recursion.** In a mutually recursive group (§6.2), either every call is structurally decreasing, or every member has a `decreasing` clause with measures of the same type. Well-founded recursion then packs the members' parameters in a `PSum`, and their results must be in the same universe.
- **Calls the checker does not see.** A group is split by the calls that its bodies make, after elaboration. So declarations that the dependency order joined only through a method selector it could not resolve (§6.2) are not recursive.

### 6.10 Attributes

```
Attribute = attribute [ Arguments ] .
```

Attributes precede a declaration, on their own lines or on the same line. These attributes are defined:

| Attribute | Applies to | Meaning |
|---|---|---|
| `@simp` | theorem | adds the theorem to the default `simp` set (§7.8). Its statement, after its parameters and hypotheses, is an equation `a == b`, an equivalence `p <-> q`, a negation `!p` (used as `p <-> False`), or another proposition `p` (used as `p <-> True`). Its left side may not be a parameter. The set of a package holds its own `@simp` theorems, those of the packages it imports, directly or not, and the prelude's. |
| `@priority(n)` | instance | instance resolution priority (§6.8) |
| `@class` | inductive type | makes the type a class with several constructors, as `Decidable` (§6.8) |

Later milestones may add more. An unknown attribute is an error, and so is an attribute on a kind of declaration it does not apply to.

### 6.11 Directives

```
Directive = directive Expr .
```

Directives are top-level commands to the checker. They do not affect the declarations around them, and variables (§6.4) are not in scope in them. Because declaration order does not matter (§6.2), directives run after the whole package has been checked, in file order. Their output goes to standard output. A directive that fails, for example on an ill-typed expression, is an error.

| Directive | Effect |
|---|---|
| `#check e` | prints the type of `e`. If `e` is the bare name of a declaration, it prints the declaration's signature, with its implicit and level parameters, and inserts no arguments. Otherwise, implicit arguments that nothing determines are not an error: they are printed as metavariables named after their parameters, as in `List.Nil : List[?A]`. |
| `#reduce e` | prints the normal form of `e`, computed by kernel reduction |
| `#eval e` | like `#reduce`, for closed terms of data types such as `Nat`, `List`, or `String`, printed as values. Lists, which have no literal syntax, are printed as `[a, b, c]`. |
| `#print name` | prints the declaration `name` |
| `#axioms name` | lists the axioms that `name` depends on, including `sorry` |

### 6.12 Grammar summary

```
SourceFile    = PackageClause ";" { ImportDecl ";" } { TopLevelDecl ";" } .
TopLevelDecl  = { Attribute [ ";" ] } Declaration | Directive .
Declaration   = VarDecl | FuncDecl | TheoremDecl | AxiomDecl | TypeDecl | InstanceDecl .

VarDecl       = "var" ( VarSpec | "(" { VarSpec ";" } ")" ) .
FuncDecl      = "func" [ Receiver ] identifier Signature Expr [ Decreasing ] Block .
TheoremDecl   = "theorem" [ Receiver ] identifier Signature Expr [ Decreasing ] TacticBlock .
AxiomDecl     = "axiom" identifier Signature Expr .
TypeDecl      = "type" identifier [ TypeParams ] TypeSpec .
InstanceDecl  = "instance" identifier [ TypeParams ] Expr LiteralValue .

TypeSpec      = "=" Expr | InductiveType | StructType | InterfaceType .
InductiveType = "inductive" [ Parameters ] [ Expr ] "{" { CtorDecl ";" } "}" .
StructType    = "struct" [ Expr ] "{" { FieldDecl ";" } "}" .
InterfaceType = "interface" [ Expr ] "{" { MemberDecl ";" } "}" .
```

The remaining productions are given in §6.1–§6.11 and §5.

### 6.13 Predeclared names

As in Go, a *universe block* encloses all packages. It holds the declarations of the prelude, the package `std/prelude`, and every package sees them without importing it.
- **Shadowing.** A package-level declaration may shadow a predeclared name, as in Go.
- **Capitalization.** The capitalization rule (§6.3) does not apply to predeclared names, so the Boolean constructors are `true` and `false`, as in Go. As in Go, `true` and `false` are predeclared names in their own right, so they need no expected type.
- **Builtins.** The prelude contains the types and interfaces that built-in syntax refers to (§8.5).

| Names | Meaning |
|---|---|
| `True` (constructor `Intro`), `False` | the true and the false proposition |
| `Eq` (constructor `Refl`, methods `Symm`, `Trans`), `CongrArg` | equality, written `==`, and its basic lemmas |
| `HEq` (constructor `Refl`, method `ToEq`), `Cast`, `HEqCast` | heterogeneous equality, for constructor fields whose types depend on earlier fields (§8.4) and for `switch` (§5.11); `ToEq` holds by K-like reduction (§8.3) |
| `And` (fields `left`, `right`), `Or` (constructors `Inl`, `Inr`), `Not`, `Iff` (fields `mp`, `mpr`) | connectives, written `&&`, `\|\|`, `!`, `<->` |
| `Exists` (constructor `Intro`) | existential quantifier, written `exists` |
| `Nonempty`, `Decidable` (a class, constructors `IsFalse`, `IsTrue`) | inhabitedness and decidability, with instances for `Bool` conditions, `==`, `<`, `<=` on `Nat` and `Int`, and the connectives of decidable propositions |
| `Bool` (constructors `false`, `true`), `and`, `or`, `not`, `decide` | Booleans (§5.7) |
| `Nat` (constructors `Zero`, `Succ`) | natural numbers, with the arithmetic operators and decidable `==`, `<`, `<=` |
| `List` (constructors `Nil`, `Cons`) | lists |
| `Int` (constructors `OfNat`, `NegSucc`; methods `Neg`, `Add`, `Sub`, `Mul`, `Le`, `Lt`), `NegOfNat`, `SubNatNat`, `NonNeg` | integers: `OfNat(n)` is `n`, and `NegSucc(n)` is `-(n + 1)`, as in Lean. The operators and numerals at `Int` go through the methods, by instances; `a <= b` is `NonNeg(b - a)`, and `a < b` is `a + 1 <= b` |
| `Char` (constructor `OfNat`, field `val`), `String` (field `data`, a `List[Char]`) | characters, strings |
| `Prod` (fields `fst`, `snd`), `Sigma` (fields `fst`, `snd`), `ULift`, `Quot` | pairs, dependent pairs, universe lifting, quotients |
| `PUnit` (constructor `Mk`), `PProd` (fields `fst`, `snd`) | the unit type and pairs in any universe, `Prop` included, used by `Below` (§8.4) |
| `Add`, `Sub`, `Mul`, `Div`, `Mod`, `Pow`, `Neg`, `LT`, `LE`, `BitAnd`, `BitOr`, `BitXor`, `Complement`, `ShiftLeft`, `ShiftRight`, `OfNat`, `Index`, `Coe`, `Trans`, `WellFoundedRelation` | the interfaces behind operators, numerals, index notation, conversions, `calc`, and `decreasing`, with instances for `Nat` (arithmetic, order, numerals, measures), `Int` (arithmetic, order, numerals, and the coercion from `Nat`), `Bool` (bitwise), `Prod` (measures), and `==` (`calc`) |
| `Ite`, `Dite`, `SorryAx` | the targets of `if` and `sorry` (§8.5) |
| `Acc` (constructor `Intro`, methods `Inv`, `Fix`, `FixEq`), `WellFounded` (field `apply`, methods `Fix`, `FixEq`), `InvImage`, `InvImageWf`, `Lex` (constructors `Left`, `Right`), `LexWf`, `NatLtWf`, `PSum` (constructors `Inl`, `Inr`) | well-founded recursion (§6.9): accessibility, well-founded relations and the recursion they allow with its unfolding, inverse images, the lexicographic order, the order of `Nat`, and sums for mutual recursion. They need no axioms, so recursion through them computes (§8.3). |
| `Nat.Lt`, `Nat.LeRefl`, `Nat.LeStep`, `Nat.LeTrans`, `Nat.LtSuccSelf`, `Nat.LtSucc`, `Nat.LtSuccCases`, `Nat.AccLt` | the order of `Nat` as a relation, and the lemmas behind `NatLtWf`, the default proof of `decreasing` obligations, and `calc` (§7.6) |

Everything else in the standard library is imported explicitly, such as `std/logic` and `std/classical`:

| Package | Contents |
|---|---|
| `std/eq` | substitution, congruence, transport along equations of types (`Eq.Mp`, `Eq.Mpr`, `Cast`), and heterogeneous equality |
| `std/logic` | the axiom `Propext`, function extensionality (`Funext`), and the laws of the connectives, of `True`, `False`, and `exists` |
| `std/list` | `Length`, `Append`, `Map`, `Foldr`, `Foldl`, `Reverse`, `Filter`, `Get`, and the membership predicate `Mem`, with their laws |
| `std/classical` | the axiom `Choice`, indefinite description, excluded middle (`Em`), double negation, and proof by contradiction |
| `std/algebra` | the classes `Semigroup`, `Monoid`, `CommMonoid`, `Group`, `CommGroup`, `Semiring`, `Ring`, and `CommRing`, generic lemmas such as `UnitUnique` and `NpowAdd`, and instances for `Nat` and `Int` |

Lemmas about a type of the prelude are methods on it (§6.5), as `n.AddComm(m)`. The laws of `Nat` and `Int` are in the prelude, because the proofs that automation builds use them (§7.8): those of `+`, `*`, the order, subtraction, division, and remainder on `Nat`, and those of a commutative ring and of the order on `Int`, with `Trans` instances for `calc`.

## 7. Tactics

A tactic proof is a script that builds a proof term step by step. The tactics transform a *proof state* until nothing is left to prove. The resulting term is then checked by the kernel like any other (§8). A bug in a tactic can make a proof fail, but it can never make a false statement provable.

### 7.1 Proof state

The proof state is a list of *goals*. Each goal consists of:
- a *local context*: the variables and hypotheses available, with their types;
- a *target*: the type of the term still to be constructed. For a theorem, this is the proposition still to be proved.

The first goal is the *main goal*. Unless stated otherwise, a tactic works on the main goal. It may close the goal, replace it with new goals, or change its context or target.

The checker displays goals as follows, in ASCII form (§4.6): each hypothesis on a line of its own, with its name and type, a let-bound one with its value after `=`, then the target after `|-`. In a diagnostic, each line is a note, and several goals are numbered.

```
k Nat
ih add(0, k) == k
|- add(0, Nat.Succ(k)) == Nat.Succ(k)
```

The proof state starts and ends as follows:
- **Start.** A tactic block starts with one goal: the statement of the theorem, or the expected type of a `proof { … }` expression. The parameters are in the local context.
- **Success.** The block succeeds when its tactics have closed every goal.
- **Errors.**
  - **Goals left.** Goals that remain at the end of the block are an error, and the message lists them.
  - **No goals.** A tactic that runs when there are no goals is an error.
  - **Failure.** A tactic that fails is an error at that tactic, and the message shows the goals at that point. The declaration is rejected.

### 7.2 Tactic blocks

```
TacticBlock = "{" TacticSeq "}" .
TacticSeq   = [ Tactic { ";" Tactic } [ ";" ] ] .
ProofExpr   = "proof" TacticBlock .
```

Tactic blocks appear in two places:
- **Theorem bodies.** The body of a `theorem` is a tactic block (§6.6).
- **Proof expressions.** `proof { … }` (§5.13) is an expression usable anywhere a term is expected, for example as a field of an instance, or as the measure obligations of `decreasing` (§6.9). Its expected type must be known.

Tactics are separated by newlines or `;`, following the semicolon rule (§4.3): `simp add; rewrite ih` is two tactics on one line.

**Tactic names.** Tactic names (`intro`, `exact`, `rfl`, and so on) are ordinary identifiers. They are recognized as tactics only at the start of a tactic. The same holds for the words `at`, `generalizing`, and `only` inside tactics. A line of the form `names := e` is always a local definition (§7.3), even if a name coincides with a tactic name.

### 7.3 Local definitions

The local definitions of blocks (§5.10) are also tactics. They add to the context of the main goal. They take the place of Lean's `have`, `let`, and `obtain`:

```go
h := LeTrans(h1, h2)                  // h: the type of LeTrans(h1, h2)
var h a <= c = LeTrans(h1, h2)        // the type given explicitly
var h a <= c = proof { … }            // proved by a nested tactic block
n, hn := hex                          // destructure: hex proves exists(n Nat) P(n)
```

The kinds of local definition are:
- **Proofs.** A local definition of a proof (a term whose type is a proposition) adds a hypothesis. Its value is forgotten.
- **Other terms.** A definition of any other term adds a local definition whose value remains visible (`let`).
- **Destructuring.** Destructuring (§5.10) replaces the main goal with one goal in which the components are named. It is case analysis on a single-constructor type (§7.5), so it may take apart an existential only when the target is a proposition.

### 7.4 Basic tactics

Each tactic is listed with its syntax, its effect on the main goal, and when it fails.

**`intro`**: `intro x, y, {z, hz}`
- **Effect.** Moves leading parameters of the target into the context, under the given names. The target must be a function type, `forall`, `->`, or `!P`, which unfolds to `P -> False`. Patterns destructure as they go: `{z, hz}` takes apart a pair or an existential. Without names, `intro` introduces all leading parameters, named as in the target. A name that clashes with one in the context gets primes added (`x'`).
- **Fails if** the target, after unfolding definitions, has fewer parameters than names given.

**`exact`**: `exact e`
- **Effect.** Closes the main goal with the term `e`, elaborated with the target as its expected type.
- **Fails if** `e` does not have the target's type, or if a hole in `e` cannot be inferred.

**`apply`**: `apply e`
- **Effect.** The type of `e` is a function type whose final result matches the target, as for a lemma `func(…) R`. `apply` matches `R` against the target, filling in arguments by unification. The explicit arguments that unification does not determine become new goals, in parameter order.
- **Fails if** `R` does not match the target for any number of arguments, or if an implicit argument remains undetermined.

**`rfl`**: `rfl`
- **Effect.** Closes a target `a == b` or `a <-> b` in which `a` and `b` are definitionally equal.
- **Fails if** they are not definitionally equal.

**`rewrite`**: `rewrite h1, <-h2` and `rewrite h at h3`
- **Effect.** Each rule is an equation `a == b`, an equivalence `a <-> b`, or a lemma ending in one, whose parameters are filled in by the first match. The rule replaces every occurrence of `a` with `b`. With `<-`, it replaces `b` with `a`. The rules apply in order. With `at`, they apply to the named hypotheses instead of the target. Afterwards, `rewrite` tries `rfl`.
- **Matching.** The first match is found in the order of the subterms, outermost first. A subterm matches if it has the same head as `a`, and its arguments unify with `a`'s: the head is not unfolded to make them match. Its occurrences, which are definitionally equal to `a`, are the ones replaced. An equivalence needs the axiom `Propext` of `std/logic` (§8.7), and waits for it (M8).
- **Fails if** the left-hand side does not occur, or if replacing it would make the goal ill-typed.

**`show`**: `show P`
- **Effect.** Replaces the target with `P`, which must be definitionally equal to it. It is used to unfold a definition or to document the expected goal.
- **Fails if** `P` is not definitionally equal to the target.

**`constructor`**: `constructor`
- **Effect.** The target is an inductive type. Applies the first constructor whose result type matches, as `apply` would. For `A && B` it leaves goals `A` and `B`. For `A <-> B` it leaves the two directions.
- **Fails if** no constructor matches.

**`left`, `right`**: `left`, `right`
- **Effect.** For an inductive type with exactly two constructors, such as `A || B`, applies the first or the second constructor respectively.
- **Fails if** the target is not such a type.

**`exists`**: `exists e1, e2`
- **Effect.** For a target `exists(x A, y B) P(x, y)`, supplies the witnesses and leaves the goal `P(e1, e2)`. Then it tries `rfl`.
- **Fails if** the target has fewer existential quantifiers than witnesses given, or a witness has the wrong type.

**`assumption`**: `assumption`
- **Effect.** Closes the main goal with a hypothesis whose type is definitionally equal to the target.
- **Fails if** there is no such hypothesis.

**`contradiction`**: `contradiction`
- **Effect.** Closes the main goal if the context is contradictory. Hypotheses are examined after unfolding definitions, so `h isOdd(0) == true` counts as `false == true`. The context is contradictory if it contains:
  - a proof of `False`;
  - proofs of both `P` and `!P`;
  - a proof of `a != a`;
  - an equation between different constructors, such as `Zero == Succ(n)`.
- **Fails if** none of these is found.

**`exfalso`**: `exfalso`
- **Effect.** Replaces the target with `False`.
- **Fails:** never.

**`unfold`**: `unfold f, List.append` and `unfold f at h`
- **Effect.** Replaces the named definitions with their bodies in the target, or in the named hypotheses. The names are applied in the order given, so `unfold f, g` can unfold a `g` that the unfolding of `f` exposed. A recursive function is unfolded by one step, using its defining equations. Its unfolding equation `f.Unfold`, used when it has no leaf equations, is applied once, though the calls it exposes match it too. So only occurrences whose arguments select a case are unfolded: `unfold add` turns `add(m, Succ(k))` into `Succ(add(m, k))`, but leaves `add(Succ(k), m)` unchanged.
- **Fails if** none of the names occurs.

**`revert`**: `revert x, h`
- **Effect.** Moves the named variables and hypotheses from the context back into the target as parameters. Hypotheses that depend on them are moved too. This is the inverse of `intro`.
- **Fails if** a name is not in the context.

**`sorry`**: `sorry`
- **Effect.** Closes the main goal without proof. The declaration is accepted with a warning and marked as incomplete (§6.6).
- **Fails:** never.

### 7.5 Case analysis and induction

```go
cases h {
case Inl(ha): …
case Inr(hb): …
}

induction n generalizing m {
case Zero:        …
case Succ(k, ih): …
}
```

```
CasesTactic     = "cases" Expr [ CaseBlock ] .
InductionTactic = "induction" identifier [ "generalizing" IdentifierList ] [ CaseBlock ] .
CaseBlock       = "{" { TacticCase } "}" .
TacticCase      = ( "case" identifier [ "(" [ IdentifierList ] ")" ] | "default" ) ":" TacticSeq .
```

**`cases e`** splits the main goal by the constructors of `e`'s type. `e` is any term of an inductive type: a variable, a hypothesis, or a compound term. There is one new goal per constructor that can produce `e`.
- **Indices.** Constructors that are impossible because of the indices are left out automatically. For example, `cases` on a proof of `Even(1)` leaves no goals.
- **Substitution.** In each goal, `e` is replaced by the constructor applied to new variables. Equations between indices are solved by substitution.
- **Terms.** A term that is not a variable is generalized first: its occurrences in the target are replaced by a new variable, which the cases replace in turn.
- **Fails if** the type of `e` is not inductive, or if `e`'s type is a proposition and the target is not.

`cases` and destructuring are compiled like `switch` (§5.11), so they treat indices the same way, and `intro` patterns and local destructuring may nest.

**`induction x`** works like `cases x`, but for each recursive field it also adds an *induction hypothesis*: the target with `x` replaced by that field.
- **Variable only.** `x` must be a local variable of an inductive type, whose indices are distinct variables. They are generalized with `x`, as are the hypotheses that depend on them. `x` may be a proof of an inductive predicate.
- **Generalizing.** `generalizing m` first reverts `m`, along with the hypotheses that depend on `x`, so the induction hypothesis holds for all values of `m`. In each new goal, `m` and the reverted hypotheses are introduced again under their original names.
- **Fails if** `x` is not a local variable of an inductive type.

**Case blocks.** With a case block, each constructor is handled by its own clause, which must close its goal.
- **Clause names.** A clause names the constructor, with names for its new variables: first the fields, in order, then the induction hypotheses for `induction`. Implicit constructor parameters are not named, as in patterns (§5.11). `_` leaves a variable unnamed. Clauses may come in any order.
- **`default`.** `default:` handles every constructor not otherwise listed, with the same tactics.
- **Errors.** A constructor that is neither listed nor covered by `default` is an error, and so is a clause for an impossible constructor.
- **Clause bodies.** As in `switch`, a clause body runs up to the next `case` or the closing `}`.

**Without a case block,** the new goals are left in constructor order. Their variables are named after the constructor's fields, and induction hypotheses are named `ih`, with primes added as needed (§7.4, `intro`).

### 7.6 Calculations

`calc` proves a goal by a chain of relations:

```go
calc {
    a + 0 == a       : AddZero(a)
    _     <= a + b   : LeAddRight(a, b)
    _     <  a + b + 1 : LtSucc(a + b)
}
```

```
CalcTactic = "calc" "{" { CalcStep ";" } "}" .
CalcStep   = Expr ":" Expr .
```

- **Steps.** Each step is a relation, a colon, and a proof of the relation. The proof is a term, or `proof { … }`. In every step after the first, `_` stands for the right-hand side of the previous step.
- **Chaining.** Consecutive steps `r(a, b)` and `s(b, c)` are combined by an instance of `Trans[A, r, s, t]`, which gives `t(a, c)`. The prelude chains `==` with any relation, on either side, and `<=` and `<` on `Nat` and on `Int` with each other. For example, `==` with `<` gives `<`, and `<=` with `<` gives `<`.
- **Result.** The chain proves the first left-hand side related to the last right-hand side, and `calc` closes the main goal with it.
- **Fails if** a step's proof has the wrong type, two relations cannot be chained, or the result is not definitionally equal to the target.

### 7.7 Structuring and combinators

The combinators reuse Go's block structure, not new operators:

| Form | Effect | Fails if |
|---|---|---|
| `{ tactics }` | Focuses on the main goal. The other goals are hidden while the block runs, and the block must close the goal. Use it to handle the goals of `constructor` or `apply` one by one. | the block fails, or leaves goals |
| `try { tactics }` | Runs the block. If it fails, restores the proof state and continues. | never |
| `try { t1 } else { t2 }` | Runs `t1`. If it fails, restores the state and runs `t2`. `else try { … } else { … }` chains further alternatives. | the last alternative fails |
| `for { tactics }` | Runs the block repeatedly, until it fails or no longer changes the proof state. It may run zero times. | never |
| `all { tactics }` | Runs the block on every goal, in order. | the block fails on any goal |

```go
constructor
{ exact ha }                      // first goal: A
{ exact hb }                      // second goal: B

cases h
all { simp }                      // on every resulting goal

try { rfl } else { simp add }
```

```
FocusTactic = TacticBlock .
TryTactic   = "try" TacticBlock [ "else" ( TryTactic | TacticBlock ) ] .
ForTactic   = "for" TacticBlock .
AllTactic   = "all" TacticBlock .
```

### 7.8 Automation

These tactics search for proofs. Like every tactic, they only build terms, which the kernel checks:

| Tactic | Effect |
|---|---|
| `simp`, `simp f, h`, `simp only f, h`, `simp at h` | Rewrites with the default `simp` set (the `@simp` theorems, §6.10), plus the listed definitions and lemmas, until nothing changes. Then closes the goal if it became trivial. `only` uses just the listed ones. `at h` works on hypothesis `h`. Fails if nothing changed. |
| `decide` | Closes a decidable proposition by evaluating its decision procedure with kernel reduction. Fails if it evaluates to false, or does not reduce. |
| `omega` | Closes goals of linear arithmetic over `Nat` and `Int`. Fails if the goal is not provable by linear arithmetic. |
| `auto`, `auto f, g` | Searches for a proof, depth first with backtracking, to a depth of 5. Its steps are `intro`, `assumption`, `rfl`, `contradiction`, `decide` on closed targets, `omega`, `constructor` on `&&`, `<->`, and `True`, `left` and `right`, destructuring `&&` and `exists` hypotheses, and applying hypotheses and the listed lemmas. A step that leaves goals must close them within the depth. Fails, with the proof state unchanged, if no proof is found. |

- **simp.** Terms are rewritten bottom-up, with `==` proofs combined by `CongrArg`, in the arguments of applications that are not types, proofs, instances, or dependent. Propositions are rewritten with `<->` proofs, through `&&`, `||`, `!`, `->`, and `<->`, and through `==` by rewriting its sides. So `simp` needs no axiom, and it does not rewrite under binders, nor inside a proposition used as a term. A rule with hypotheses applies when they follow from hypotheses in scope or from `simp`, to a depth of 2. A rule that only permutes its parameters, as `AddComm`, applies only when it makes the term smaller in a fixed order of terms, so it cannot loop. Closed arithmetic on `Nat` literals is computed, and closed decidable propositions are decided. A rewrite of more than 5000 steps is an error.
- **omega.** The facts are the hypotheses and the negation of the target, made of `+`, `-`, `*` and `/` and `%` by literals, `<`, `<=`, `==`, `!=` on `Nat` and `Int`, and `&&`, `||`, `!`, and `->`. Natural numbers become non-negative integers, with truncated subtraction split by cases, and `x / k` and `x % k` new atoms with their bounds. Disjunctions are split by cases. The facts are refuted by Fourier–Motzkin elimination with tightening, which, as in Lean, has no dark and grey shadows, so it can fail on goals that hold. Its certificate is checked by `CheckSound` of the prelude, by computation.
- **The library of automation** is in the prelude, since the proofs that tactics build must work in every package: `OfDecideEqTrue`, the congruence lemmas of `simp`, and the reflected linear arithmetic of `omega`, with the laws of `Nat` and `Int` it needs.

### 7.9 Grammar summary

```
TacticBlock = "{" TacticSeq "}" .
TacticSeq   = [ Tactic { ";" Tactic } [ ";" ] ] .
Tactic      = LocalDecl
            | "intro" [ PatternList ]
            | "exact" Expr
            | "apply" Expr
            | "rfl"
            | "rewrite" RewriteRule { "," RewriteRule } [ Location ]
            | "show" Expr
            | "constructor" | "left" | "right"
            | "exists" ExprList
            | "assumption" | "contradiction" | "exfalso"
            | "unfold" QualifiedName { "," QualifiedName } [ Location ]
            | "revert" IdentifierList
            | "sorry"
            | CasesTactic | InductionTactic | CalcTactic
            | FocusTactic | TryTactic | ForTactic | AllTactic
            | SimpTactic | "decide" | "omega" | "auto" [ ExprList ] .
RewriteRule = [ "<-" ] Expr .
Location    = "at" IdentifierList .
QualifiedName = identifier { "." identifier } .
SimpTactic  = "simp" [ "only" ] [ ExprList ] [ Location ] .
```

Quoted tactic names other than the keywords `exists`, `for`, and `sorry` are identifiers recognized by position (§7.2). The scrutinee of `cases` is a header context (§5.12).

## 8. Semantics

Goproof source is translated by the *elaborator* into a small core language, which is checked by the *kernel* (M2). Only the kernel is trusted. Termination checking, instance resolution, tactics, and `switch` compilation all happen in the elaborator. They are trusted only insofar as their output passes the kernel. This section defines the core language, its typing rules, and how each surface construct maps to it.

### 8.1 Core terms

```
Level ℓ  ::= 0 | ℓ+1 | max(ℓ, ℓ) | imax(ℓ, ℓ) | u          (u a level parameter)

Term  e  ::= Sort(ℓ)                          universe
           | c[ℓ…]                            constant, with level arguments
           | x                                variable
           | e e                              application
           | λ(x : e). e                      abstraction
           | Π(x : e). e                      dependent function type
           | let x : e := e; e                local definition
           | n | s                            natural number or string literal
           | e.i                              projection of field i of a structure
```

The kernel represents bound variables by de Bruijn indices. Binder names, and whether a binder is explicit, implicit, or instance-implicit, are kept only for the elaborator and for display. The kernel ignores them.

### 8.2 Environment

The kernel checks a sequence of *declarations*, each with a fully qualified name (§8.9) and a list of level parameters:

| Declaration | Content | Unfolds? |
|---|---|---|
| definition | type and value | yes (δ) |
| theorem | statement (a proposition) and proof | only to compute (§8.3) |
| axiom | type only | never |
| inductive group | types, constructors, generated eliminators | (ι-reduction, §8.4) |
| quotient primitives | `Quot`, `Quot.Mk`, `Quot.Lift`, `Quot.Ind` | (ι-reduction for `Quot.Lift`) |

A declaration may use only declarations already in the environment. The elaborator adds declarations group by group in dependency order (§6.2). Recursive groups reach the kernel already compiled to non-recursive terms (§8.5), so the kernel never sees a recursive definition.

**Built-in declarations.** Some declarations come from the kernel, not from source code:
- **Natural numbers.** The kernel declares `Bool`, `Nat`, and the operations on `Nat` that it computes on literals: `Pred`, `Add`, `Sub`, `Mul`, `Pow`, `Div`, `Mod`, `Beq`, and `Ble`. Each operation is an ordinary definition by `Nat.Rec`, checked like any other, so literal arithmetic always agrees with it. The prelude refers to these declarations; it does not redeclare them.
- **Strings.** The prelude declares `List`, `Char` with `Char.OfNat`, and `String` with `String.Mk`. Before it accepts string literals, the kernel checks that these declarations have exactly the expected types, so that every literal's expansion is well-typed (§8.3).
- **Quotients.** The kernel declares the quotient primitives and `Quot.Sound` (§8.4, §8.7). It does so only after checking that `Eq` and `Eq.Refl` have exactly the prelude's types, since `Quot.Sound` produces equations.

### 8.3 Typing rules

The rules are those of the Calculus of Inductive Constructions with a non-cumulative universe hierarchy, as in Lean 4. Informally:

- **Universes.** `Sort(ℓ)` has type `Sort(ℓ+1)`. `Prop` is `Sort(0)`, and `Type(n)` is `Sort(n+1)`. There is no `Type : Type`, and universes are not cumulative: `Nat : Type` does not imply `Nat : Type(1)`. `ULift` moves a type up.
- **Function types and impredicativity.** If `A : Sort(u)` and `B : Sort(v)`, possibly depending on `x : A`, then `Π(x : A). B : Sort(imax(u, v))`. Here `imax(u, v)` is `0` when `v` is `0`, and `max(u, v)` otherwise. So a `forall` whose body is a proposition is itself a proposition, whatever it quantifies over. This is why `forall(n Nat) n + 0 == n` is in `Prop`.
- **Abstraction, application, and local definitions.** These are typed as usual. Application substitutes the argument into the result type. A `let` body is checked with the definition's value visible.
- **Conversion.** If `e : A` and `A` is definitionally equal to `B`, then `e : B`.

**Definitional equality** is the least congruence closed under these rules:

| Rule | Meaning |
|---|---|
| β | `(λ(x : A). b) a` ≡ `b[a/x]` |
| δ | a constant ≡ its definition, with level arguments substituted |
| ζ | `let x := v; b` ≡ `b[v/x]` |
| ι | an eliminator applied to a constructor ≡ the corresponding case (§8.4). If the eliminated value is a proof, of a type in `Prop`, theorems at its head are unfolded until it is a constructor application. |
| η | `λ(x : A). f x` ≡ `f` |
| structure η | `x` ≡ `Mk(x.1, …, x.n)`, for `x` of a structure type |
| proof irrelevance | `p` ≡ `q` whenever `p, q : P` and `P : Prop` |
| literals | `n` ≡ `Succ(…Succ(Zero))`. The kernel computes `+`, `-`, `*`, `/`, `%`, `^`, `==`, and `<=` on literals directly, with arbitrary precision, treating `Zero` as `0`. As in Lean, `^` is computed only for exponents up to 2²⁴; a larger power stays unreduced. A string literal ≡ `String.Mk(List.Cons(Char.OfNat(c₁), …, List.Nil))`, one character per code point. |

Levels are compared up to the equations of `max` and `imax`. Proof irrelevance is why theorems need not be unfolded for definitional equality: any two proofs of the same statement are already equal.

**Theorems in ι-reduction.** Theorems unfold in one place only: in ι-reduction, a proof being eliminated is unfolded until it is a constructor application. This makes well-founded recursion compute (§6.9): it eliminates `Acc` (§8.6), which reduces only on `Acc.Intro`, while well-foundedness is proved by theorems. Lean 4's kernel unfolds theorems everywhere. Unfolding is sound by proof irrelevance, since any proof of the proposition would do. A proof that uses an axiom stays stuck, so a definition by well-founded recursion computes only if its well-foundedness proof is free of axioms.

### 8.4 Inductive types

An inductive group (§6.7.2) is accepted if all of the following hold:

1. **Well-formed types.** Each type has the form `Π(params). Π(indices). Sort(ℓ)`, and all types of the group have the same parameters.
2. **Constructor types.** Each constructor has the form `Π(params). Π(fields). T(params, idx…)`. The parameters are those of the type, unchanged, and `T` is one of the group's types.
3. **Strict positivity.** In each field type, the group's types do not occur at all, or the field type is `Π(y : B…). T'(params, idx…)`, where the `B`s and `idx…` do not mention the group's types. So `Node(children Forest[A])` and `Lim(f func(Nat) Ord)` are allowed, but `Bad(f func(Bad) Nat)` is not.
4. **Universe.** If the type is not in `Prop`, each field's type must live in a universe no larger than the type's own.

For each type `T`, the kernel generates an eliminator `T.Rec`:
- **Motive.** It takes a *motive* `C : Π(indices). Π(t : T(params, indices)). Sort(w)`.
- **Minor premises.** It takes one *minor premise* per constructor, which receives the fields and an induction hypothesis for each recursive field.
- **Major premise.** It takes the *major premise*, the value being eliminated.
- **ι-reduction.** `T.Rec` applied to a constructor reduces to that constructor's minor premise, applied to the fields and to the recursive results.

**Elimination from `Prop`.** A type in `Prop` may in general be eliminated only into `Prop`: its motive must have `w = 0`. The exception is a type with at most one constructor, all of whose fields are proofs or appear in the indices of the constructor's result. Such a type may be eliminated into any universe. `False`, `And`, and `Eq` qualify. `Or` and `Exists` do not. So a proof of `exists(n Nat) P(n)` cannot be taken apart to compute a natural number. That is why destructuring an existential requires a propositional target (§5.10, §7.3).

**K-like reduction.** Some types in `Prop` have one constructor with no fields, such as `Eq`, whose left side is a parameter. For these, `T.Rec` reduces on *any* proof of the right type, not only on the constructor: a proof `h` of `a == a` is treated as `Eq.Refl`. This follows Lean 4, and makes `Eq.Rec` compute on proofs built from axioms or theorems.

The elaborator derives further constants from `T.Rec`, as Lean 4 does. They are ordinary definitions, checked by the kernel like any other:
- **`T.CasesOn`** is `T.Rec` without induction hypotheses: its arguments are the parameters, the motive, the indices, the value, and one case per constructor, which receives the fields. `switch` and destructuring compile to it.
- **`T.Below(t)`** is the type of the results of recursion on the values structurally smaller than `t`: for each recursive field `f` of `t`, the motive at `f` paired with `T.Below(f)`, nested in `PProd`s that end with `PUnit`.
- **`T.BRecOn(t, F)`** is course-of-values recursion: `F` computes the result for a value from the results in its `Below`. Structural recursion compiles to it (§6.9).
- **`T.NoConfusionType(P, v1, v2)`** reduces, for values built by the same constructor, to `(equal fields → P) → P`, and for different constructors to `P`. Fields whose types depend on earlier fields are compared with `HEq`, and proofs are not compared.
- **`T.NoConfusion(h)`**, given `h` proving `v1 == v2`, proves `T.NoConfusionType(P, v1, v2)`. So equal constructor applications have equal fields, and different constructors are never equal. Pattern matching on inductive families and the tactics `cases` and `contradiction` use it.

For a mutual group, `Below` and `BRecOn` take a motive for every type of the group, and `BRecOn` one function `F` for each. Types in `Prop`, and types that eliminate only into `Prop`, get only `CasesOn`; recursion on their proofs goes through `Rec` (§6.9).

**Structures** (§6.7.3) are inductive types with one constructor, `T.Mk`. Field access `x.f` is the primitive projection `x.i`, with structure η.

**Quotients.** The kernel has built-in `Quot[A](r)`, `Quot.Mk`, `Quot.Lift`, and `Quot.Ind`, as in Lean 4. `Quot.Lift(f, h)(Quot.Mk(r, a))` reduces to `f(a)`. The equation `Quot.Mk(r, a) == Quot.Mk(r, b)` for related `a` and `b` is the axiom `Quot.Sound` (§8.7).

### 8.5 From surface to core

| Surface (§5–§7) | Core |
|---|---|
| `Prop`, `Type(n)`, `Sort(u)` | `Sort(0)`, `Sort(n+1)`, `Sort(u)` |
| `func(x A) B`, `forall(x A) B`, `A -> B` | `Π(x : A). B` |
| `[x A]` bracket parameter | `Π`, marked implicit or instance-implicit for the elaborator only |
| `func(x A) { e }` | `λ(x : A). e` |
| `f(a, b)` | `f a b`, with implicit and instance arguments inserted |
| `T(e)` (conversion) | `e`, or `Coe.coe S T inst e` with `inst : Coe S T` if `e` has type `S` |
| `x := e` in a block | `let x := e; …` |
| `x.f` (field) | projection `x.i` |
| `x.f(…)` (method) | `T.f x …` |
| `T{…}`, `{…}` | `T.Mk …` (constructor application) |
| `a == b` | `Eq a b` |
| `A && B`, `A \|\| B`, `!A`, `A <-> B` | `And A B`, `Or A B`, `Not A` (`A → False`), `Iff A B` |
| `exists(x A) P` | `Exists (λ(x : A). P)` |
| arithmetic and comparison operators | interface members (§5.7) |
| `42` at type `T` | `42` if `T` is `Nat`, otherwise `OfNat.ofNat T inst 42` |
| `if c { a } else { b }` | `Ite c inst a b`, with `inst : Decidable c` |
| `if h := c { a } else { b }` | `Dite c inst (λ(h : c). a) (λ(h : ¬c). b)` |
| `decide(p)` | `decide p inst`, with `inst : Decidable p` |
| `switch`, destructuring, `cases` | `T.CasesOn` |
| structural recursion | `T.BRecOn` (§8.4) |
| `decreasing` recursion | `WellFounded.Fix`, on the parameters packed in `PSigma`s, with the measure's order |
| mutual recursion | the `BRecOn` of the group, with the members' results tupled in `PProd`s, or well-founded recursion on a `PSum` of the packed parameters |
| `func` | definition |
| `theorem` | theorem |
| `axiom` | axiom |
| `type T = E` | definition, unfolded eagerly by the elaborator |
| `type T inductive {…}`, `struct` | inductive group |
| `interface` | structure, marked as a class for the elaborator |
| `instance` | definition, registered for instance resolution |
| `var` declarations | extra leading `Π` parameters of each including declaration |
| `proof { … }` | the term built by the tactics |
| `sorry` | the axiom `SorryAx T` (§8.7) |

Implicitness, instances, coercions, operators, methods, and `var` are all resolved by the elaborator. The kernel sees only fully explicit terms.

### 8.6 Termination

The kernel has no termination checker, and needs none. The elaborator compiles every recursive definition into a non-recursive term, built from eliminators (structural recursion) or `WellFounded.Fix` (well-founded recursion, §6.9). The proof obligations of well-founded recursion become arguments of that term, so the kernel checks them like any other proof. A definition that does not terminate cannot be expressed this way, so a bug in the termination checker can cause a rejection, but never an inconsistency.

**How recursion compiles.** The body is elaborated first, with the declaration's recursive calls as calls of a local. Then each call is replaced:
- **Structural recursion.** The body becomes the function of `T.BRecOn`. A call becomes a projection from the `Below` of a smaller value.
- **Well-founded recursion.** The body becomes the function of `WellFounded.Fix`. A call becomes an application of its induction hypothesis to the arguments and to a proof of the obligation.

In both cases, the `Below` or the induction hypothesis mentions the parameters. Each `T.CasesOn` in the body generalizes it, as a `switch` generalizes the locals that depend on its scrutinee (§5.11). So at each call it is about the parameters as the cases have refined them.

**Computation.** Both forms compute. `#eval` of a definition by well-founded recursion unfolds the prelude's proofs that `<` and the lexicographic order are well-founded (§8.3). These proofs use no axioms.

**Equation theorems.** For convenience, the elaborator also states the defining equations of each recursive function as theorems, for `unfold` and `simp` (§7). They live in the function's namespace (§5.1, §8.9):
- **Leaf equations.** The body's case tree, as compiled from its `switch`es on the parameters and on the fields of their cases, gives one equation per leaf, `f.Eq1`, `f.Eq2`, … in the order of the leaves. Its left side is the function applied to the patterns of the leaf, with natural numbers written as numerals and `n + k`. Its right side is the leaf's value, with the recursive calls as calls of `f`. The leaves do not overlap, so the equations need no hypotheses. Their parameters, the pattern variables, are implicit:

  ```go
  add.Eq1[m Nat]() add(m, 0) == m
  add.Eq2[m, k Nat]() add(m, k + 1) == Nat.Succ(add(m, k))
  ```

  A `default` case that the tree splits gives several equations. A function with more than 64 leaves has none.
- **Unfolding.** `f.Unfold` states `f(xs) == body` for all parameters `xs`, with the parameters of `f` and the recursive calls in the body as calls of `f`. It exists whatever the number of leaves.
- **Proofs.** With structural recursion, the equations hold by computation, so their proofs are `Eq.Refl`. With well-founded recursion, each is `WellFounded.FixEq` at the leaf, after which the rest computes. `f.Unfold` is proved by the case split of the body, with equations as motives.
- **Splits below the head.** A case split that is not at the head of a leaf, as in `Nat.Succ(switch n {…})`, splits the leaf too: `under.Eq2[k Nat]() under(k + 1) == Nat.Succ(under(k))`. Then both sides compute.
- **Index equations.** A split that solves index equations (§5.11) gives leaf equations for the constructors whose indices match the scrutinee's, solving for the constructors' fields; those whose indices conflict have none. Its unfolding equation is proved by a `switch` on the same value, which solves the equations as in §5.11.
- **Limits.** There are no equations, neither leaf nor unfolding ones, when a split's indices neither match nor conflict. Nor for theorems, or functions that are not recursive: `unfold` unfolds those by δ.

### 8.7 Axioms

The kernel trusts the following, and nothing else.

**Quotient soundness.** This axiom is built into the kernel together with the quotient primitives. It is shown here in Goproof notation. Its qualified name is not valid in a source `axiom` declaration (§6.6):

```go
axiom Quot.Sound[u Level, A Sort(u), r func(A, A) Prop, a, b A](h r(a, b)) Quot.Mk(r, a) == Quot.Mk(r, b)
```

**The axioms of the standard library.** These are declared in source code, in packages `std/logic` and `std/classical`:

```go
axiom Propext[a, b Prop](h a <-> b) a == b       // package std/logic
axiom Choice[u Level, A Sort(u)](h Nonempty[A]) A          // package std/classical
```

- **`Propext`** makes equivalent propositions equal. `rewrite` with an equivalence relies on it.
- **`Choice`** turns non-emptiness into an element. Excluded middle, `forall(p Prop) p || !p`, follows from `Choice`, `Propext`, and `Quot.Sound`. So it is a theorem in `std/classical`, not an axiom. `std/classical` proves it, as `Em`, by Diaconescu's argument, with function extensionality (`Funext` in `std/logic`, from `Quot.Sound`).
- **Funext.** Function extensionality follows from `Quot.Sound` and is a theorem.

**When they may be used.**
- **Consistency.** These axioms are consistent together, as they are in Lean 4. Any declaration may use them.
- **Reporting.** `#axioms name` (§6.11) reports which axioms a declaration depends on, so constructive results can be told apart from classical ones.
- **Computation.** Reduction stops at axioms: a term built with `Choice` does not compute under `#eval`, `#reduce`, or `decide`. This is the only practical difference between using them and not.

**User axioms and `sorry`.**
- **User axioms.** An `axiom` declaration in user code is a new assumption. It is reported by `#axioms` in the same way, and it is the user's responsibility.
- **`sorry`.** `sorry` elaborates to the special axiom `SorryAx(T)`, which the checker always reports with a warning. A theorem whose `#axioms` list includes `SorryAx` is not proved.

### 8.8 What the kernel trusts

The trusted base of a proof consists of:
1. the kernel (M2);
2. the axioms of §8.7, and any user axioms reported by `#axioms`;
3. the statements of the theorems being relied on, as read by a person.

The rest of the system is not trusted: the parser, the elaborator, instance resolution, termination checking, tactics, and automation. An error in any of these can only cause a correct proof to be rejected, or produce a term that the kernel then rejects.

### 8.9 Names in the core

Every declaration has a fully qualified kernel name. It consists of the import path of its package, then its namespace path (a type name for constructors, eliminators, and methods), then its own name:

```
"std/prelude".Nat                the type
"std/prelude".Nat.Succ           a constructor
"std/prelude".Nat.Rec            its eliminator
"std/classical".Em               a theorem
"example/lemmas".Nat.Double      a method on Nat, declared in another package (§6.5)
"example/lemmas".Add.Eq2         an equation of a recursive function (§8.6)
"example/lemmas".Nat.Double.Unfold   the unfolding equation of a method
```

A function or theorem has a namespace of its own, which holds its equation theorems. A use of `f.Eq1` depends on `f` in the declaration order (§6.2).

Because the declaring package is part of the name, methods on the same type declared in different packages never clash in the kernel. Only selector resolution can be ambiguous (§6.5).

Name resolution (§5.1), declaration order (§6.2), and visibility (§6.3) are enforced by the elaborator. The kernel ignores visibility: an unexported definition still unfolds wherever it is used, through the definitions that mention it. Visibility restricts only which names source code may refer to.

## Appendix A. Open questions

None at present.

## Appendix B. Diagnostics

The checker reports errors, warnings, and notes in the style of GCC, on standard error. Output of directives goes to standard output (§6.11), so the two can be separated.

**Format.** Each diagnostic starts with the source position and the severity:

```
proof.gp:7:11: error: type mismatch
    7 |     exact h
      |           ^
proof.gp:7:11: note: expected b == a
proof.gp:7:11: note: found    a == b
```

- **Header.** The header line is `file:line:column: severity: message`. Lines and columns start at 1, and columns count Unicode code points. The severity is `error`, `warning`, or `note`.
- **Source excerpt.** As in GCC, the header is followed by the source line, with a caret under the column.
- **Notes.** Additional information follows in `note:` lines at the same position, for example the expected and actual types, or the goals at a failing tactic (§7.1).
- **Order.** Diagnostics are reported in source order, files in order of their names.
- **Position.** A diagnostic is positioned at the smallest construct responsible for it:
  - a token, an expression, or a tactic;
  - for unsolved goals, the closing `}` of the tactic block (§7.1);
  - for a problem with a whole declaration, such as a statement that is not a proposition, its first line;
  - for a problem with a recursive group (§6.2), the first declaration of the group in source order;
  - for `sorry`, the `sorry` itself.
- **Elaboration errors.** After an error in an expression, the checker goes on with the rest of the declaration, with an error term in place of the expression, so that independent errors are all reported. Errors that follow only from an earlier one are not. A declaration with an error is not added to the environment, and declarations that use it are skipped without further errors.
- **Recovery.** After a lexical or syntax error, the checker skips to the next top-level declaration: the next line that begins, in its first column, with a declaration keyword, an attribute, or a directive, as in formatted source. So each declaration reports at most one lexical or syntax error, and no further diagnostics.
- **Limits.** Constructs nested more than 1000 levels deep are a syntax error, so that no input can exhaust the checker's stack.

**Colors.** Diagnostics are colorized when standard error is a terminal, with GCC's default colors:
- the position is bold;
- `error:` is bold red, `warning:` bold magenta, and `note:` bold cyan;
- the caret is green.

The option `-color=auto|always|never` overrides this, like GCC's `-fdiagnostics-color`. The default is `auto`. A non-empty `NO_COLOR` environment variable disables colors in `auto` mode.
