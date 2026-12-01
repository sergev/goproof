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

The identifier `_` on its own is the *blank identifier*. It names nothing. Its meaning in patterns and terms (wildcard or hole) is defined in §5.

Whether an identifier is exported from its package is decided by Go's capitalization rule or by another rule. This is part of T3, in §6.

#### 4.4.1 Look-alike letters

Some allowed letters look the same as others but are different code points, so they form different identifiers. Examples are Latin `a` and Cyrillic `а`, Latin `o` and Greek `ο`, and plain `x` and mathematical bold `𝐱`. A proof could then appear to use a lemma that it does not actually use.

Such names are not errors. Instead, the checker reports a **warning** in each of the following cases:

1. **Mixed scripts.** An identifier contains letters from Cyrillic and also from Latin or Greek, as in `nаt` with a Cyrillic `а`. Letters from Letterlike Symbols, Mathematical Alphanumeric Symbols, and subscripts do not count toward any script. A mix of only Latin and Greek is allowed, because names such as `hα` and `fβ'` are normal in mathematics.
2. **Confusable identifiers.** Two different identifiers that are both visible in the same package have the same *skeleton*. The skeleton is defined by Unicode Technical Standard #39, "Unicode Security Mechanisms", which maps each character to a representative of its look-alike class. For example, `x` and `𝐱` have the same skeleton, and so do the all-Latin `cop` and the all-Cyrillic `сор`. The warning is reported at the identifier declared later, and it names the other identifier.

The checker does not change or normalize identifiers. Warnings only point out names that may be confused.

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
decreasing   forall       match        sorry        Prop
Sort         Type         inductive
```

Unlike Go's predeclared types such as `int`, the universes `Prop`, `Type`, and `Sort` are keywords. Their arguments are universe levels, not terms, so they need their own syntax (§5).

Tactic names are not keywords. Examples are `intro`, `exact`, `rfl`, `induction`, `simp`, and `calc`. They are ordinary identifiers, interpreted as tactics only inside a `proof` block (§7). Outside proof blocks they can be used as names freely.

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

The formatter (M9) rewrites the Unicode forms to ASCII by default, just as `gofmt` produces a single canonical form. Unicode characters outside this table are not operators. If such a character is not a letter, it is a lexical error.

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

*TBD (T2).* Application, function types, lambdas, implicit arguments, universes, `match`, logical notation, and operator precedence.

## 6. Declarations

*TBD (T3).* Packages, imports, visibility, `func`, `theorem`, `axiom`, `inductive`, `struct`, `interface`, instances, recursion, directives, and attributes.

## 7. Tactics

*TBD (T4).*

## 8. Semantics

*TBD (T5).*

## Appendix A. Open questions

- **Unicode aliases.** Should the formatter normalize them to ASCII (the current choice), keep them as written, or offer both behind a flag?
- **`noncomputable`.** Roadmap.md lists it as an escape hatch. However, Goproof generates no code, and `#eval` works by kernel reduction, which already gets stuck on axioms. So the keyword seems unnecessary, and it is not reserved here. Confirm this, and update Roadmap.md in T8.
- **Look-alike warnings.** Should there be a way to suppress a look-alike warning (§4.4.1) for a deliberate name? Should the confusable check also cover imported packages, or only the current package?
- **Prime versus character literal.** `x'a'` lexes as the identifier `x'a`, followed by an apostrophe that starts a character literal, which is a lexical error. Check whether this needs special treatment or a clearer error message.
