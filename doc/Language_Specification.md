# The Goproof Language Specification

## 1. Introduction

Goproof is a proof assistant with the syntax of Go. Its logic is dependent type theory: a variant of the Calculus of Inductive Constructions, as in Lean 4. Propositions are types, and a proof of a proposition is a term of that type.

This document defines the language: its lexical structure, its grammar, and its meaning. Where Goproof follows Go, it says so briefly. Where it differs, it says how.

A Goproof program is a set of packages. A package holds definitions, theorems, and their proofs. The checker reads the packages, translates them into a small core language, and has a *kernel* check every declaration. Only the kernel is trusted (§8.8). Goproof generates no code: evaluation (`#eval`, `#reduce`) is reduction by the kernel.

![The path of a declaration through the checker. Only the kernel is trusted.](figures/trust.svg)

## 2. Notation

The syntax is given in Extended Backus-Naur Form (EBNF), as in the Go specification:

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

The operators are, in increasing precedence: `|` alternation, `()` grouping, `[]` option (0 or 1 times), and `{}` repetition (0 or more times). Lowercase production names are lexical tokens; CamelCase names are non-terminals. Tokens are in double quotes `""` or back quotes. `a … b` is the set of characters from `a` through `b`.

The examples are checked: every Go-highlighted example in this document is a part of a package that checks, unless it is marked as a fragment or as an example of errors.

## 3. Source code representation

Source code is Unicode text in UTF-8, in files with the extension `.gp`. The text is not normalized: an accented code point differs from a letter followed by a combining accent. A byte order mark (U+FEFF) is ignored at the start of a file, and is an error anywhere else.

### 3.1 Characters

```
newline        = /* the Unicode code point U+000A */ .
unicode_char   = /* an arbitrary Unicode code point except newline */ .
unicode_letter = /* a code point allowed by the letter rule below */ .
subscript      = /* U+2080 … U+2089 (₀ … ₉) and U+2090 … U+209C (ₐ … ₜ) */ .
```

**Letter rule.** A code point is a `unicode_letter` if one of the following holds:

1. Its General Category is Lu, Ll, Lt, or Lo, and its script is Latin, Greek, or Cyrillic, including their extension blocks: `é ß ł ŋ`, `α λ Ω ἀ`, `ж Я ї ђ`.
2. It is a letter (Lu, Ll, Lt, Lo) in the Letterlike Symbols block, U+2100–214F: `ℕ ℤ ℚ ℝ ℂ ℵ ℓ ℏ ℒ ℱ`. Symbols of the block, such as `℃` and `℘`, are not letters.
3. It is in the Mathematical Alphanumeric Symbols block, U+1D400–1D7FF, with General Category Lu, Ll, or Nd: `𝔤 𝒪 𝕜 𝐱 𝟙`. These digits may start an identifier.

These are excluded even when rule 1 accepts them:

- **Modifier letters** (Lm), such as `ᵀ ⁱ ⁿ ʰ`, and the ordinal indicators `ª º`. They are kept for postfix notation such as `Aᵀ`. The subscripts `ₐ … ₜ` are Lm too, but are allowed by the `subscript` production.
- **Fullwidth Latin letters**, U+FF21–FF3A and U+FF41–FF5A, which copy ASCII letters.
- **The Ohm, Kelvin, and Angstrom signs**, U+2126, U+212A, U+212B, which duplicate `Ω`, `K`, `Å`.

Unlike in Go, digits in identifiers are only the ASCII digits `0`–`9`.

### 3.2 Letters and digits

```
letter        = unicode_letter | "_" .
decimal_digit = "0" … "9" .
binary_digit  = "0" | "1" .
octal_digit   = "0" … "7" .
hex_digit     = "0" … "9" | "A" … "F" | "a" … "f" .
```

## 4. Lexical elements

### 4.1 Comments

Comments are Go's. A *line comment* runs from `//` to the end of the line. A *general comment* runs from `/*` to the first `*/`, and does not nest. A general comment without newlines acts as a space; any other comment acts as a newline.

A *doc comment* is the comment group directly before a top-level declaration, with no blank line between. It documents that declaration. A comment group directly before the `package` clause documents the package.

### 4.2 Tokens

The tokens are identifiers, keywords, operators and punctuation, literals, directives, attributes, and semicolons. White space (space, tab, carriage return, newline) separates tokens and is otherwise ignored, except that a newline may insert a semicolon (§4.3). At each point, the longest sequence of characters that forms a token is taken.

### 4.3 Semicolons

The grammar uses `;` as a terminator. As in Go, most semicolons are inserted automatically:

1. A semicolon is inserted after the last token of a line if that token is
   - an identifier;
   - an integer, character, or string literal;
   - one of the keywords `break`, `continue`, `fallthrough`, `return`, `sorry`, `Prop`, `Type`, `Sort`;
   - one of `)`, `]`, `}`;
   - an attribute or a directive.
2. A semicolon may be omitted before a closing `)` or `}`, and before the `case` or `default` of the next clause.

The consequences are Go's:

- The opening brace of a block is on the same line as its header: `func`, `theorem`, `proof`, `inductive`, `switch`, and the rest.
- An expression split across lines breaks after a binary operator or an opening bracket, never before.
- Constructors, fields, members, and tactics are separated by newlines.

```go
theorem AddZero(n Nat) n + 0 == n { // brace on the same line
	rfl // ";" inserted after rfl
}
```

### 4.4 Identifiers

An identifier names a declaration, a variable, a constructor, a field, or a tactic. It is a letter followed by letters, digits, and subscripts, and may end with primes:

```
identifier = letter { letter | decimal_digit | subscript } { "'" } .
```

```
a    _x9    natAdd    αβ    x₁    h'    ih''    Gödel    лемма    ℕ    𝔤    𝟙
```

- **Primes.** An apostrophe directly after an identifier character is a prime; elsewhere it starts a character literal. So `f('a')` passes a character, and `f(a')` the identifier `a'`. A prime must not be followed directly by a letter, digit, or subscript: `x'a` is an error.
- **Blank.** `_` alone is the *blank identifier*. It is a wildcard in patterns and a hole in terms (§5.1).
- **Exported.** An identifier that starts with an uppercase letter is exported (§6.3).

#### 4.4.1 Look-alike letters

Different code points may look the same, such as Latin `a` and Cyrillic `а`, or `x` and `𝐱`. Such names are allowed, but the checker warns:

1. **Mixed scripts.** An identifier mixes Cyrillic with Latin or Greek letters. Latin and Greek may mix (`hα`), and symbols, mathematical letters, and subscripts count for no script. The warning is given once per file, at the first occurrence.
2. **Confusable identifiers.** Two different identifiers declared in the package, at top level or locally, have the same *skeleton*, as defined by Unicode Technical Standard #39 (data of Unicode 16.0). So `x` and `𝐱` are confusable, and so are Latin `cop` and Cyrillic `сор`. The warning is at the later declaration, in file name order, and names the other one. Imported names are not compared.

Warnings cannot be suppressed; rename the identifier instead.

### 4.5 Keywords

All 25 keywords of Go are reserved, though some have no meaning in Goproof. Using one of those is a syntax error.

```
break        default      func         interface    select
case         defer        go           map          struct
chan         else         goto         package      switch
const        fallthrough  if           range        type
continue     for          import       return       var
```

Goproof adds:

```
axiom        exists       instance     proof        theorem
decreasing   forall       inductive    sorry        Prop
Sort         Type         Level
```

The universes `Prop`, `Type`, `Sort`, and the pseudo-type `Level` are keywords, because their arguments are levels, not terms (§5.2). Tactic names, such as `intro`, `exact`, and `simp`, are not keywords. They are identifiers, read as tactics only at the start of a tactic (§7.2).

### 4.6 Operators and punctuation

```
+    &    &&   ==   !=   (    )
-    |    ||   <    <=   [    ]
*    ^    !    >    >=   {    }
/    <<   ->   <-   <->  ,    ;
%    >>   ~    =    :=   .    :
...
```

Compared with Go:

- **Added:** `->` (implication and function types), `<->` (if and only if), and `<-` (reverse rewriting, `rewrite <-h`).
- **Removed:** the assignment operators such as `+=`, and `++`, `--`, `&^`. There are no mutable variables.
- **Changed:** `^` is exponentiation. `~` is exclusive or (binary) and complement (unary), the two meanings of Go's `^`.

Some Unicode characters are other spellings of ASCII tokens, and produce the same token:

| Unicode | ASCII | | Unicode | ASCII |
|:---|:---|:---|:---|:---|
| `→` U+2192 | `->` | | `≠` U+2260 | `!=` |
| `←` U+2190 | `<-` | | `≤` U+2264 | `<=` |
| `↔` U+2194 | `<->` | | `≥` U+2265 | `>=` |
| `∀` U+2200 | `forall` | | `¬` U+00AC | `!` |
| `∃` U+2203 | `exists` | | `∧` U+2227 | `&&` |
| `∨` U+2228 | `\|\|` | | | |

The ASCII form is canonical: the formatter rewrites the Unicode forms to it, and the checker displays it. The table is closed. Other symbols, such as `∈ ⊆ ∘ ×`, are not tokens, and are an error outside comments and literals; they are reserved for library notation. So are the characters `?`, `$`, and `\`, except that `simp?`, with no space, is the name of a tactic (§7.8).

### 4.7 Integer literals

An integer literal is a natural number, in Go's syntax: an optional base prefix (`0b`, `0o`, `0x`, in either case), and `_` between digits or after the prefix.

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

Unlike Go, literals have no bound. The legacy octal form `0755` is an error. There are no floating-point or imaginary literals: `1.5` and `1e9` are errors. The type of a literal is given in §5.8.

### 4.8 Character literals

A character literal is one Unicode code point, in single quotes, with Go's rune syntax and escapes:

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

### 4.9 String literals

String literals are Go's: *raw* between back quotes, spanning lines, without escapes, and with carriage returns dropped; and *interpreted* between double quotes, with the escapes of §4.8.

```
string_lit             = raw_string_lit | interpreted_string_lit .
raw_string_lit         = "`" { unicode_char | newline } "`" .
interpreted_string_lit = `"` { unicode_value | byte_value } `"` .
```

### 4.10 Directives

A directive is a top-level command to the checker (§6.11): `#` directly followed by an identifier.

```
directive = "#" identifier .
```

```
#check   #eval   #reduce   #print   #axioms
```

### 4.11 Attributes

An attribute marks a declaration (§6.10): `@` directly followed by an identifier.

```
attribute = "@" identifier .
```

## 5. Terms and types

Types are terms, so Goproof has one syntactic category, the *expression*, for values, types, propositions, and proofs. `Nat`, `0`, `n + 0 == n`, and a proof of it are all expressions. The elaborator, not the parser, decides what an expression denotes. Typing rules are in §8.

### 5.1 Names and selectors

An identifier in an expression is resolved in this order:

1. a local name: a parameter, local definition, or pattern variable;
2. a variable of a `var` declaration (§6.4);
3. a declaration of the package, or of a package imported with `.`;
4. a predeclared name (§6.13);
5. a constructor of the expected type. If the expected type is an inductive type `T` with a constructor `c`, then `c` means `T.c`. This also holds in patterns, where the expected type is that of the scrutinee. With no expected type, an unqualified constructor is an error.

`_` as an expression is a *hole*, a term to be inferred: `f[_, Nat](x)`. An unsolved hole is an error.

A *selector* `x.f` means the first of these that applies:

1. **Package member.** `x` is an imported package, and `f` an exported name of it: `logic.Em`.
2. **Namespace member.** `x` is a type, and `f` a constructor, eliminator, derived constant, or method in its namespace: `Nat.Succ`, `List.Rec`, `List.Length`.
3. **Field.** The type of `x` is a structure, or a single-constructor inductive type with named fields, with a field `f`: `p.x`, and `h.left` for `h` proving `A && B`. Fields promoted by embedding count (§6.7.3).
4. **Equation.** `x` names a function or theorem, and `f` is `Unfold` or `Eq` followed by a number: an equation theorem of `x` (§8.6), such as `add.Eq1`.
5. **Method.** A method `f` is declared for the head of the type of `x`: `x.f` is that method applied to `x` (§6.5). So `xs.Length()` is `List.Length(xs)`.

### 5.2 Universes

```
Universe = "Prop" | "Type" [ "(" Level ")" ] | "Sort" "(" Level ")" .
Level    = int_lit | identifier | Level "+" int_lit
         | "max" "(" Level "," Level ")" | "imax" "(" Level "," Level ")"
         | "(" Level ")" .
```

| Syntax | Core | Meaning |
|:---|:---|:---|
| `Prop` | `Sort(0)` | propositions: impredicative and proof-irrelevant |
| `Type` | `Sort(1)` | ordinary types, such as `Nat` |
| `Type(n)` | `Sort(n+1)` | higher universes |
| `Sort(u)` | `Sort(u)` | any universe, `Prop` included |

![The universes. Each is a term of the next; Prop is impredicative.](figures/universes.svg)

A *level* is a literal, a level parameter, `u + n`, `max(u, v)`, or `imax(u, v)`. `max` and `imax` are special only in levels.

**Level parameters** are bracket parameters of the pseudo-type `Level`, written before the other bracket parameters:

```go
func id[u Level, A Sort(u)](x A) A { x }
```

`Level` may appear only there. A level parameter after another bracket parameter, `func(u Level)`, or `Level` as a type elsewhere, is a syntax error.

- **Inference.** Level arguments are normally inferred.
- **Explicit levels.** A keyed bracket argument gives a level: `ULift[v: 2, A: Nat]`. Positional bracket arguments skip level parameters.
- **Undetermined levels.** A level that nothing determines is an error at the declaration, suggesting a keyed argument. Levels never default, and never become new parameters silently.

### 5.3 Function types

The dependent function type (Π-type) is written as a Go function type. A parameter's name may occur in later parameter types and in the result:

<!-- fragment -->
```go
func(n Nat) Vec[A](n)               // dependent: the result mentions n
func(x, y Nat, h x <= y) Nat        // several parameters
func(Nat, Nat) Bool                 // unnamed parameters
Nat -> Nat -> Bool                  // arrows
```

```
FuncType      = "func" Signature Expr .
Signature     = [ TypeParams ] Parameters .
TypeParams    = "[" TypeParamDecl { "," TypeParamDecl } [ "," ] "]" .
TypeParamDecl = IdentifierList ( Expr | "Level" ) .
Parameters    = "(" [ ParamList [ "," ] ] ")" .
ParamList     = ParamDecl { "," ParamDecl } .
ParamDecl     = [ IdentifierList ] Expr .
IdentifierList = identifier { "," identifier } .
```

- **Names.** As in Go, either every parameter of a list is named or none is. In `func(a, b Nat)`, `a` and `b` are names; in `func(A, B) C`, types. `_` names a parameter that is not used.
- **Currying.** `func(x A, y B) C` is `func(x A) func(y B) C`. `A -> B` is `func(A) B`, and `->` associates to the right.
- **Extent.** The result type extends as far right as possible: `func(n Nat) n + 0 == n` is `func(n Nat) (n + 0 == n)`.
- **Implicit parameters.** Parameters in brackets are *implicit*: their arguments are inferred from the other arguments and the expected type, as Go infers type arguments. They must be named, and the brackets must not be empty.
- **Instance parameters.** A bracket parameter whose type is a class (§6.7.4) is *instance-implicit*: its argument is found by instance resolution (§6.8). As with Go's constraints, `[M Monoid]` is short for `[M T, _ Monoid[M]]`, where `T` is the type of `Monoid`'s parameter. With several names, each gets its instance: `[M, N Monoid]` is `[M T, _ Monoid[M], N T, _ Monoid[N]]`.
- **No auto-bound implicits.** Every variable is declared, as a parameter or with `var` (§6.4). `List[A]` with an undeclared `A` is an error.

### 5.4 Quantifiers

```
QuantExpr = "forall" Signature Expr | "exists" Parameters Expr .
```

`forall` is a synonym of `func` for propositions. `exists` builds `Exists`. Several parameters nest:

<!-- fragment -->
```go
forall(n Nat) n + 0 == n                  // = func(n Nat) n + 0 == n
forall[A Type](xs List[A]) xs.Length() >= 0
exists(n Nat) n > 0                       // Exists(func(n Nat) n > 0)
exists(x, y Nat) x < y                    // exists(x Nat) exists(y Nat) x < y
∀(n ℕ) ∃(m ℕ) n < m                       // Unicode spellings
```

Unlike in a function type, bare identifiers in a quantifier are names with inferred types: `forall(x) P(x)`. The body extends as far right as possible.

### 5.5 Function literals

```
FuncLit = "func" Signature [ Expr ] Block .
```

A function literal (λ-abstraction) is Go's, with a block as body (§5.10):

<!-- fragment -->
```go
func(x Nat) Nat { x + 1 }           // full form
func(x Nat) { x + 1 }               // result type inferred
func(x) { x + 1 }                   // parameter type inferred
func[A Type](x A) A { x }           // implicit parameter
```

As in quantifiers, bare identifiers are parameter names. The block after the signature tells a literal from a type; see §5.12 for where `{` cannot start one. Several parameters are curried, as in the type.

### 5.6 Application and conversion

```
Arguments = "(" [ ExprList [ "," ] ] ")" | "(" [ ExprList "," ] "..." [ "," ] ")" .
TypeArgs  = "[" TypeArg { "," TypeArg } [ "," ] "]" .
TypeArg   = [ identifier ":" ] Expr .
ExprList  = Expr { "," Expr } .
```

**Application** is Go's call: `f(a, b)`, which is `f(a)(b)`. Partial application is allowed: `add(1)` has type `Nat -> Nat`. `f()` is `f`, so a constant may be written `Nil` or `Nil()`.

**Implicit arguments** are inserted and inferred. Where the expected type is written as a function type with implicit parameters, `func[x, y A]() …` or `forall[x, y A]() …`, a term other than a function literal or a proof is taken as `func[x, y A]() { term }`, so that its own implicit arguments can refer to them: a theorem `Symm[a, b A](h r(a, b)) r(b, a)` is a value of type `forall[a, b A]() r(a, b) -> r(b, a)`. A type that only unfolds to such a function type, through a definition, is used as it is. To give implicit arguments, write them in brackets before the arguments, as Go's instantiation. Bracket arguments are all positional or all keyed:

- **Positional** arguments match the implicit parameters in order, skipping level parameters. `_` leaves one to inference, and trailing ones may be left out.
- **Keyed** arguments `name: e` name an implicit, level, or instance parameter. For a level parameter, `e` is a level. A key is an identifier, not `_`.

**The rest of the arguments.** `...` as the last argument, `f(a, b, ...)`, stands for the remaining explicit parameters of `f`'s type, as written: a result type that only unfolds to a function type is not taken apart.
- **Holes.** Each remaining parameter becomes a hole, as `_`.
- **Proofs.** Once the call's arguments are elaborated and its type has met the type expected, each hole whose type is a proposition is proved. A proof is a hypothesis in scope or a part of one, its conjunctions taken apart after unfolding, or the symmetric form of a hypothesis `a == b` or `a != b`; of several, the latest is taken. Failing that, `saturate` (§7.8) proves it.
- **Other holes** must be determined by then, by unification or by those proofs.
- **Errors** are reported at the `...`: a proposition not proved, or a hole left undetermined.

```go
axiom Pt() Type

axiom Mid(a, b Pt, h a != b) exists(m Pt) m != a && m != b

theorem Some(a, b Pt, h b != a) exists(m Pt) m != a && m != b {
	exact Mid(a, b, ...) // h is NeSymm(h)
}
```

```go
import "std/list"

func xs() List[Nat] { List.Cons[_](1, Nil) } // same as Cons(1, Nil)
func n() Nat { List.Length[Nat](xs) }
func sum() Nat { xs.Foldr[B: Nat](func(x, acc) { x + acc }, 0) } // only B
func up() Type(2) { ULift[v: 2, A: Nat] }                        // a universe level
```

**Index notation.** `e[…]` is one syntactic form, and the elaborator picks its meaning. If `e` has implicit parameters, it is instantiation. Otherwise, `c[i]` is `Index.index(c, i)`, through an instance of `Index[C, I, E]` for the types `C` of `c` and `I` of `i`; the instance determines the result type `E` (§6.13). An index whose type depends on the indexed value, as a position `Fin[xs.Length()]` in the list `xs`, is not index notation: the list's method `xs.At(i)` takes it (§9).

**Conversion.** If `T` is a type, `T(e)` elaborates `e` at type `T`, inserting a coercion if needed. It is how a type annotation is written:

<!-- fragment -->
```go
Int(n)              // a Nat coerced to Int
Nat(5)              // the literal 5 at Nat
(A && B)(h)         // h, checked to prove A && B
```

The elaborator tells conversion from application by the type of `T`: a universe makes a conversion, which takes one argument; a function type makes an application.

**Coercions.** In a conversion `T(e)`, where `e` has type `S` and `S` does not unify with `T`, the elaborator inserts `Coe.coe(e)` through an instance of `Coe[S, T]` (§6.13). The prelude coerces `Nat` to `Int`. As in Go, conversions are explicit: a coercion is inserted only by a conversion, never where a term is merely used at another type, so the reader sees where each one is applied. `Int(a - b)` subtracts natural numbers, truncating, and `Int(a) - Int(b)` subtracts integers.

### 5.7 Operators

| Precedence | Operators | Associativity |
|:---|:---|:---|
| 8 | `^` | right |
| 7 | unary `!` `-` `~` | prefix |
| 6 | `*` `/` `%` `<<` `>>` `&` | left |
| 5 | `+` `-` `\|` `~` | left |
| 4 | `==` `!=` `<` `<=` `>` `>=` | none |
| 3 | `&&` | right |
| 2 | `\|\|` | right |
| 1 | `->` | right |
| 0 | `<->` | none |

Function types and quantifiers bind even more loosely: their bodies extend as far right as possible. Function literals, `if`, and `switch` end with `}` and are operands.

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

- **`^` is exponentiation.** It binds tighter than unary minus (`-x^2` is `-(x^2)`), associates to the right, and its right operand may have a sign: `x^-1`.
- **Comparisons do not associate.** `a == b == c` is an error.
- **`~`** is exclusive or (binary) and complement (unary).
- **`&&` and `||` associate to the right**, as `And` and `Or` nest.
- **`<->` binds loosest**: `A -> B <-> C` is `(A -> B) <-> C`.

**Meaning.**

| Syntax | Meaning |
|:---|:---|
| `a == b` | `Eq(a, b)`, a proposition |
| `a != b` | `!(a == b)` |
| `A && B`, `A \|\| B`, `!A` | `And[A, B]`, `Or[A, B]`, `Not(A)` |
| `A -> B` | `func(A) B` |
| `A <-> B` | `Iff[A, B]` |
| `a < b`, `a <= b` | `LT.lt(a, b)`, `LE.le(a, b)` |
| `a > b`, `a >= b` | `b < a`, `b <= a` |
| `a + b`, `a - b`, `a * b`, `a / b`, `a % b`, `a ^ b`, `-a` | `Add.add`, `Sub.sub`, `Mul.mul`, `Div.div`, `Mod.mod`, `Pow.pow`, `Neg.neg` |
| `a & b`, `a \| b`, `a ~ b`, `a << b`, `a >> b`, `~a` | `BitAnd`, `BitOr`, `BitXor`, `ShiftLeft`, `ShiftRight`, `Complement` |

- **Classes.** Arithmetic, order, and bitwise operators go through the classes of the prelude (§6.13), with the instance for the operands' type. A type without an instance is an error that names the class.
- **On `Nat`,** operators elaborate directly to the kernel's functions, `Nat.Add(a, b)` and `Nat.Ble(a, b) == true`. The prelude's `Nat` instances are defined as these functions, so both forms are definitionally equal.
- **Operand types.** The operands of comparisons and arithmetic have the same type. The left operand is elaborated first and gives the right one its expected type; if the left one needs an expected type, as an unqualified constructor does, the right one goes first. So `Cons(h, t) == Cons(h, t)` needs a qualification: `List.Cons(h, t) == Cons(h, t)`.
- **Logical operators build propositions.** `==`, `&&`, `||`, and `!` always build propositions, never `Bool`s. A `Bool` operand `b` becomes `b == true`. The Boolean functions are `and`, `or`, and `not`, and `decide(P)` turns a decidable proposition into a `Bool`. `if` takes decidable propositions (§5.11), so `if a && b { … }` reads as in Go.

### 5.8 Literals

```
Literal = int_lit | char_lit | string_lit .
```

- **Integers.** An integer literal at type `Nat` is a `Nat` literal. At another type `T`, it is `OfNat.ofNat(n)` through an instance of `OfNat[T, n]`. With no expected type, it is a `Nat`. A literal argument of a call whose parameter's type is not known yet waits for the other arguments and the type expected of the call, so `AddComm(0, x)` takes the type of `x`. An expression made only of literals and operators takes the expected type for its operands, so `-2` and `2 + 3` at `Int` are integers.
- **Characters and strings** have the prelude types `Char` and `String`.

<!-- errors -->
```go
func a() Int { -2 }
func b() Nat { -2 } // ERROR "Neg"
```

### 5.9 Composite literals

A composite literal builds a value of a single-constructor type, as a structure, `And`, or `Exists`, or a list. As in Go, elements are positional or keyed by field name:

```
LiteralValue = "{" [ ElementList [ "," ] ] "}" .
ElementList  = Element { "," Element } .
Element      = [ identifier ":" ] Expr .
```

```go
type Point struct {
	x, y Int
}

func origin() Point { Point{0, 0} }
func unit() Point { Point{x: 1, y: 0} }

theorem Both(a, b Prop, ha a, hb b) a && b { exact And{ha, hb} }
```

- **Type.** The type before `{` is a type name, possibly with bracket arguments. In some header contexts (§5.12) the literal must be parenthesized.
- **Anonymous constructors.** With a known expected type, the type may be left out, generalizing Go's elision in nested literals. Extra elements nest into the last field:

<!-- fragment -->
```go
{h1, h2}          // proves A && B
{3, h}            // proves exists(n Nat) P(n), with h proving P(3)
{x, hx, hy}       // = {x, {hx, hy}}
```

**List literals.** A composite literal of type `List[A]` lists the elements, of type `A`, as Go's `[]int{1, 2, 3}` does. It stands for `List.Cons(e1, … List.Cons(en, List.Nil))`:

```go
func primes() List[Nat] { List[Nat]{2, 3, 5, 7} }
func small() List[Nat] { {1, 2} }     // the type is expected
func empty() List[Nat] { {} }         // List.Nil
func bits() List[Bool] { List{true} } // the element type is inferred
func grid() List[List[Nat]] { {{1, 2}, {}, {3}} }
```

- **The type** decides: a literal whose type, given or expected, is a `List` lists elements; any other is a constructor. The type may be `List` without its argument, which is then inferred from the elements.
- **No keys.** The elements of a list literal have no keys.
- **Empty.** `{}` is `List.Nil`. Its element type must be known: `List{}` alone is an error.

### 5.10 Blocks and local definitions

A block is a list of local definitions followed by an expression, its value. There is no `return`.

```
Block     = "{" BlockBody "}" .
BlockBody = { LocalDecl ";" } Expr [ ";" ] .
LocalDecl = IdentifierList [ "," "..." ] ":=" ExprList
          | "var" IdentifierList Expr "=" ExprList .
```

```go
func f(n Nat) Nat {
	m := n * n
	var k Nat = m + 1
	k * k
}
```

- **Let.** `x := e` and `var x T = e` define local names: `let` in the core. The value is visible to the type checker, so `x` unfolds to `e`.
- **Several names.** `a, b := e1, e2` defines both.
- **Destructuring.** Several names with *one* value take it apart, as Go's multi-value calls do. The value has a single-constructor type; each name gets a field, and the last name the rest, nested. Destructuring is a one-case `switch` (§5.11), so an existential is taken apart only when the block's value is a proof (§8.4). In a tactic block, `a, ... := e` names the rest too (§7.3).

```go
theorem Swap(a, b Prop, h a && b) b && a {
	x, y := h
	exact {y, x}
}
```

### 5.11 Conditional and switch expressions

**`if`** is an expression, and `else` is required:

```
IfExpr = "if" [ identifier ":=" ] Expr Block "else" ( IfExpr | Block ) .
```

```go
func pred(n Nat) Nat { if n == 0 { 0 } else { n - 1 } }

func safeDiv(a, b Nat) Nat { if h := b == 0 { 0 } else { a / b } }
```

The condition is a decidable proposition (§6.8), and a `Bool` condition `b` means `b == true`. With `h := c`, `h` proves `c` in the first branch and `!c` in the second. Go's `if x := f(); c` form does not exist.

**`switch`** matches values against patterns. It is an expression:

```
SwitchExpr    = "switch" ExprList "{" { CaseClause } "}" .
CaseClause    = ( "case" PatternAlts | "default" ) ":" BlockBody .
PatternAlts   = PatternList { "|" PatternList } .
PatternList   = Pattern { "," Pattern } .
Pattern       = SimplePattern [ "+" int_lit ] .
SimplePattern = "_" | Literal | PatternName [ PatternArgs ] [ "(" [ PatternList [ "," ] ] ")" ]
              | "{" [ PatternList [ "," ] ] "}" | "(" Pattern ")" .
PatternName   = identifier { "." identifier } .
PatternArgs   = "[" PatternArg { "," PatternArg } [ "," ] "]" .
PatternArg    = [ identifier ":" ] Pattern .
```

```go
func add(m, n Nat) Nat {
	switch n {
	case Zero:    m
	case Succ(k): Succ(add(m, k))
	}
}

func zip(xs, ys List[Nat]) List[Nat] {
	switch xs, ys {
	case Nil, _:                 ys
	case _, Nil:                 xs
	case Cons(x, a), Cons(y, b): Cons(x+y, zip(a, b))
	}
}
```

- **Scrutinees.** A switch may match several values. Each case has one pattern per value, separated by commas. Unlike Go's `case a, b:`, a comma does not mean "or". Alternatives are written with `|`: `case 0 | 1:`. Every alternative binds the same names, at the same types.
- **Patterns.**
  - A name that resolves to a constructor is a constructor pattern: `Zero`, `Nil`, `Vec.Nil`. Any other unqualified name is a variable.
  - `_` matches anything.
  - Constructor patterns nest: `Cons(x, Cons(y, _))`.
  - `{p, q}` matches a single-constructor value. Against a list, `{p1, …, pn}` matches a list of exactly `n` elements, as `Cons(p1, … Cons(pn, Nil))`; `{}` matches `Nil`.
  - A literal matches by equality.
  - `p + k` matches a natural number of at least `k`, and binds `p` to the rest: `case n + 1:`.
- **Implicit fields.** A constructor's implicit parameters, such as the index `n` of `Vec.Cons`, are not written, but may be bound in brackets: `Cons[k](x, t)`. A key binds one by name: `Cons[n: k](x, t)`; a key is allowed only after a simple name.
- **Case bodies.** A case body is a block body without braces, up to the next `case`, `default`, or `}`. `default:` matches everything.
- **Order and coverage.** Cases are tried in order. A switch covers every value: a missing case is an error that shows a value it misses, as `missing case Succ(_), 0` or `missing case {_}`. A case that can never match is an error. There is no `fallthrough`.
- **Refinement.** A scrutinee that is a local variable is replaced by each case's pattern in the expected type, and so are the locals whose types depend on it. The variable itself keeps its name in the case body; to use the pattern, name its parts. A scrutinee that is not a variable is matched as a value.
- **Inductive families.** Indices of the scrutinee's type that are distinct local variables are generalized with it. For other indices, each case solves the equations between its constructor's indices and the scrutinee's:
  - an equation between equal terms is dropped;
  - different constructors make the case impossible, and it needs no clause;
  - equal constructors give equations between their arguments;
  - a local variable on one side is replaced by the other side.

  Any other equation is an error that shows it. If the result type depends on the scrutinee, the scrutinee gets an equation too, solved last, when the indices agree.
- **Determined variables.** A pattern variable that the types determine, such as an index of a constructor, names the value they determine. Implicit fields that are not written are determined the same way, or are wildcards.
- **No cases.** A `switch` with no cases, on a value of a type without constructors, as `False`, or whose type rules out every constructor, as a proof of `Even(1)`, has any type: `switch h {}`.
- **Compilation.** Patterns compile to a tree of `T.CasesOn` (§8.4). Numeric literals and `p + k` compile to successors, characters to `Char.OfNat`, and strings to `String.Mk` of a list.

![How a switch on two lists compiles to a tree of CasesOn.](figures/casetree.svg)

### 5.12 Header contexts

In some positions, a `{` starts the block that follows, not a literal. These are the *header contexts*:

- the result type of a `func` or `theorem` declaration;
- the measure of `decreasing` (§6.9);
- the universe of an `inductive`, `struct`, or `interface` type;
- the type of an `instance`;
- the result type of a function literal;
- the condition of `if`, and the scrutinees of `switch`;
- the scrutinee of the `cases` tactic (§7.5).

In a header context, outside parentheses, composite literals and function literals are not recognized, and `func(…) R` is a function type. Parenthesize a literal to use it there.

Unlike Go, theorem statements, measures, `if`, `switch`, and `cases` recognize composite literals where the braces cannot be the block that follows:

- **Theorem statements and measures.** The body ends a line, so `T{…}` is a literal if its `}` is followed by more of the header: an operator, `.`, `[`, `{`, `decreasing`, or `proof`.
- **`if`.** The block is followed by `else`, so `T{…}` is a literal if its `}` is not.
- **`switch` and `cases`.** The block holds `case` and `default` clauses, so `T{…}` is a literal if its braces do not start with one. Empty braces are a literal if more of the header follows, so `switch h {}` has no cases.
- **Operands.** In these, a `{` where an operand is expected starts a literal.

```go
theorem T0(p Point) p.x == p.x { rfl } // "p.x {" starts the body

theorem OriginX(p Point) p == Point{0, 0} -> p.x == 0 {
	intro h
	rewrite h // then tries rfl, which closes the goal
}

theorem Origin() Point{0, 0}.x == 0 { rfl }

func isEmpty(xs List[Nat]) Bool {
	switch xs, List[Nat]{} {
	case {}, _: true
	default:    false
	}
}
```

<!-- continue -->
```go
type Point struct {
	x, y Int
}
```

### 5.13 Proof expressions and `sorry`

```
ProofExpr = "proof" TacticBlock .
```

`proof { … }` is an expression of the type expected at its position, built by the tactics inside (§7). Its expected type must be known.

`sorry` is an expression of any type, standing for a missing term or proof. A declaration that uses it is accepted with a warning, and is not proved (§8.7).

<!-- errors -->
```go
theorem Later(n Nat) n * 0 == 0 { sorry } // WARNING "sorry"
```

### 5.14 Grammar summary

```
Expr        = UnaryExpr | Expr binary_op Expr | FuncType | QuantExpr .
UnaryExpr   = PowerExpr | unary_op UnaryExpr .
PowerExpr   = PrimaryExpr [ "^" UnaryExpr ] .
PrimaryExpr = Operand
            | PrimaryExpr Selector
            | PrimaryExpr TypeArgs
            | PrimaryExpr Arguments
            | TypeName LiteralValue .
TypeName    = identifier { "." identifier } [ TypeArgs ] .
Operand     = Literal | identifier | "sorry" | Universe
            | "(" Expr ")" | LiteralValue | FuncLit
            | IfExpr | SwitchExpr | ProofExpr .
Selector    = "." identifier .
```

## 6. Declarations

A package is a list of top-level declarations. Each adds names to the package, and the kernel checks each before it enters the environment (§8).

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

- **Packages.** A package is a directory of `.gp` files with the same package clause. Package names are lowercase by convention.
- **Modules.** A *module* is a directory tree with a file `goproof.mod` at its root. The file holds one line, `module <path>`, possibly followed by `//` comments; the path must not start with `std`. A package's import path is the module path followed by the package's directory relative to the root: in module `example.com/proofs`, the directory `algebra/group` is the package `"example.com/proofs/algebra/group"`. There are no versions, and nothing is downloaded. Outside a module, a package may import only the standard library, and its import path is its name.
- **Import paths.** Paths that start with `std/` name the standard library, which the checker carries with it (§9). Other paths name packages of the current module.
- **Import names.** An import declares the package's name in the file's scope, or the given alias: `import l "std/list"`. With `.`, the exported names of the package are declared in the file's scope directly. With `_`, the package is imported only for its instances and methods.
- **The prelude.** Every package sees the prelude, `std/prelude`, which cannot be imported (§6.13).
- **Errors.** An import cycle is an error at the import that closes it. So are an unused import and an import of a missing package.

**Checking.** The command `goproof check` checks a directory, every package of a tree (`dir/...`), or files given on the command line, which form one package. As in Go, a tree's directories named `testdata` are skipped. Imported packages are checked first, in the same environment; only the named packages print the output of their directives. A standard library package checked from disk, as in `goproof check std/...`, imports the standard library from disk too. The option `-color=auto|always|never` controls colors (Appendix B). The exit status is 1 if there are errors.

**Memory limit.** Kernel reduction is unbounded: an `#eval`, a `decide`, or a recursive definition may need more memory than the machine has. The option `-maxmem=size` limits the heap of `goproof check`, in bytes or with a suffix `KiB`, `MiB`, or `GiB`. The default is 4GiB, or the value of `GOMEMLIMIT` when it is set. When the live heap reaches 90% of the limit, the declaration being checked fails with an error, `memory limit exceeded`, at the tactic or directive that was running, or else at the declaration; the rest of the package is not checked. The limit only makes checks fail: no declaration is accepted because of it. A reduction that runs long without allocating is stopped by the time limit instead: the option `-timeout=duration`, as `10s` or `1m`, fails a declaration or directive that takes longer, with an error `time limit exceeded`, in the same way. It has no default for `goproof check`; the language server sets one. The option `-stats` prints, to standard error, the time and peak heap of each package, and the five slowest declarations. The option `-v` makes the failures of `auto`, `simp`, and `omega` show what they tried (§7.8).

**The cache.** A package that checks with no diagnostic is cached, in `$GOPROOFCACHE` or in `goproof` under the user's cache directory. The entry holds the package's kernel declarations, its names, and the output of its directives, under a hash of its files and of its imports' keys. A later check replays the declarations through the kernel, which checks them again, so the cache is not trusted. An entry that fails is ignored, and the package is elaborated again. `-cache=false` turns the cache off.

**Export.** `goproof export` checks its arguments as `goproof check` does, then writes the kernel's records of the named packages and of everything they import, prelude included, to an export file (`.gpx`), with `-o file`, or to standard output. Nothing is written if a package has errors. The standalone verifier `gpverify` reads an export and replays its records through the kernel, without the parser, the elaborator, or the cache. It lists the axioms of declarations with `-axioms`, prints their types with `-show`, and compares the statements and definitions with those of a reference export with `-expect`. The format and the commands are described in doc/Export.md (§8.8).

**Formatting.** `goproof fmt` formats files as `gofmt` does: to standard output, or in place with `-w`. Directories are walked recursively, skipping those named `testdata` below the named ones. `-l` lists the files whose formatting differs, and `-d` shows the differences. The formatter keeps the line structure of the source, aligns cells in columns, and rewrites Unicode spellings of tokens to ASCII (§4.6). As in Go, a long header is split after `(` and commas, or after a binary operator, since a line that ends in `)` ends the declaration's header there (§4.3). A parameter list whose first parameter and closer are on different lines, or which holds comments, is written as gofmt writes one: a group of parameters per line, each followed by a comma, and the closer at the start of a line, where the statement or result follows it. A chain of one operator broken after its operators, as `p &&` newline `q &&` newline `r`, indents its continuation lines one level, all of them:

```go
theorem Swap3(
	p, q, r Prop,
	h p && q && r,
) r &&
	q &&
	p {
	x, y, z := h
	exact {z, y, x}
}
```

### 6.2 Scope and declaration order

As in Go, the top-level names of all files of a package form one *package block*, and imports are scoped to their file. A name is declared once; there is no overloading. Local names may shadow outer ones.

**Order does not matter.** A declaration may refer to any other declaration of the package, before or after it, in any file. Only `var` declarations (§6.4) are ordered: they apply to the declarations after them in their file.

The checker orders declarations by their dependencies, through signatures and bodies. A method call `x.f` depends on the method `f` of `x`'s type when that type is written in the source, as for a parameter or receiver; otherwise on every method `f` of the package. Declarations are checked in groups that refer to each other, signatures before bodies. A group of several declarations, or a declaration that refers to itself, is *recursive*:

- functions and theorems of a group are mutually recursive, and must terminate (§6.9);
- type declarations of a group are mutually inductive (§6.7.2);
- a group mixing types with functions or theorems is an error, as is a group containing an axiom or an instance.

### 6.3 Exported names

A name is *exported* if its first character is an uppercase letter (Unicode Lu or Lt): `Add`, `Δ`, `ℕ`, but not `add`, `α`, `𝔤`, or `_x`. The rule applies to package-level names, constructors, fields, interface members, and methods. Another package can use only exported names, qualified (`logic.Em`) or through a dot import. As in Go, an exported declaration may mention unexported names; importers can use it but not name those parts. The kernel ignores visibility, so definitions still unfold across packages.

### 6.4 Variable declarations

A package-level `var` declares *variables*: parameters shared by the declarations that follow, so related theorems need not repeat them. It plays the role of Lean's `variable`.

```
VarDecl = "var" ( VarSpec | "(" { VarSpec ";" } ")" ) .
VarSpec = IdentifierList Expr | TypeParams .
```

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

The theorem above is `AppendNil[A Type](xs List[A])`. It does not mention `ys`, so it does not get it.

- **Kinds.** `var x T` declares an explicit variable, `var [A Type]` an implicit one, and `var [M Monoid]` an instance-implicit one (§5.3). `var ( … )` groups specifications.
- **Scope.** A variable is in scope from its declaration to the end of its file. It is not visible in other files, and never exported. Its type may use earlier variables. A directive (§6.11) sees the variables it mentions as local names: with `var [p, q Prop]`, `#check AndSwap[p, q]` prints `AndSwap : p && q <-> q && p`.
- **Inclusion.** A declaration gets a variable as a parameter if the variable occurs in its signature, or in the type of another included variable, or if it is an instance variable whose type mentions only included variables. Included variables come first, in declaration order, with their kinds.
- **Type declarations.** For a type, the whole declaration is the signature, constructors included. Included variables become the type's first parameters.
- **Body-only use** of a variable is an error, so a statement never depends on its proof.
- **No initializer, no shadowing.** A package-level `var` has no `= e`. A parameter may not have the name of a variable in scope.

### 6.5 Function declarations

A function declaration defines a constant by a term. The constant unfolds to its body (δ-reduction, §8.3).

```
FuncDecl = "func" [ Receiver ] identifier Signature Expr [ Decreasing ] Block .
Receiver = "(" identifier Expr ")" .
```

```go
func double(n Nat) Nat { n + n }

func two() Nat { 2 } // write two or two()
```

- **Result type.** It is required, and is a header context (§5.12). As in Go, `()` is required even with no parameters.
- **Body.** A block (§5.10), whose value is the definition.
- **Propositions.** A declaration whose result type is a proposition must be a `theorem`. A function returning `Prop`, as `func Even(n Nat) Prop`, is a `func`.

**Methods.** A receiver makes a method, as in Go:

```go
var [A Type]

func (xs List[A]) len() Nat {
	switch xs {
	case Nil:        0
	case Cons(_, t): t.len() + 1
	}
}

func three() Nat { List.Cons(1, Cons(2, Cons(3, Nil))).len() } // method call
func zero() Nat { List.len(List.Nil[Nat]) }                    // method expression
```

- **Namespace.** A method lives in the namespace of its receiver type's head, after unfolding aliases: `List.len`. The receiver is its first explicit parameter.
- **Receiver types.** The receiver type's head is a type declared with `type` (§6.7), or an axiom whose type is a sort after its parameters, as `axiom Point() Type`: an axiomatized sort, whose methods are often axioms themselves (§6.6).
- **Receiver type parameters.** As in Go, identifiers that appear as bracket arguments of the receiver type and are not in scope become implicit parameters, with inferred types, before the method's own. If such a type is universe-polymorphic, as for `List`, its level must be determined; declaring the variable, as above, does that.
- **Other packages' types.** Unlike Go, a method may be declared for a type of another package, such as a lemma about `Nat`. It is visible in packages that import the declaring package. Two visible methods of one name on one type make `x.f` ambiguous; write `pkg.T.f` instead.

### 6.6 Theorems and axioms

```
TheoremDecl = "theorem" [ Receiver ] identifier Signature Expr [ Decreasing ] TacticBlock .
AxiomDecl   = "axiom" [ Receiver ] identifier Signature Expr .
```

```go
theorem AddZero(n Nat) n + 0 == n { rfl }

theorem ZeroAdd(n Nat) 0 + n == n {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): omega
	}
}
```

- **Statement.** The result type of a theorem is its *statement*, a proposition.
- **Body.** The body is a tactic block (§7), with no `proof` keyword. A term proof is given with `exact`: `{ exact Eq.Symm(h) }`.
- **Opacity.** A theorem does not unfold: by proof irrelevance, only its statement matters. The one exception is computation through well-founded recursion (§8.3).
- **Receivers and recursion.** A theorem may have a receiver, as a method. A recursive theorem is a proof by induction, and must terminate (§6.9).

```go
var [A Type]
var [a, b A]

theorem (h a == b) Flip() b == a { exact Eq.Symm(h) } // h.Flip() proves b == a
```

**Axioms.** An axiom declares a constant with a type and no value; the kernel takes it on trust. Its type need not be a proposition. `#axioms` lists the axioms a declaration depends on (§6.11, §8.7).

```go
axiom Magic(p Prop) p

theorem Everything() 1 == 2 { exact Magic(1 == 2) }

#axioms Everything // prints: Everything depends on axioms: Magic
```

An axiom may have a receiver, as a theorem may, and is then a method (§6.5). A theory over axiomatized sorts states its relations so:

```go
axiom Point() Type

axiom Line() Type

axiom (p Point) OnLine(l Line) Prop

axiom (p Point) Stays(l Line, h p.OnLine(l)) p.OnLine(l) // p.Stays(l, h)
```

### 6.7 Type declarations

```
TypeDecl = "type" identifier [ TypeParams ] TypeSpec .
TypeSpec = "=" Expr | InductiveType | StructType | InterfaceType .
```

The bracket parameters of a type are its *parameters*. They are fixed for the whole declaration, and given in brackets where the type is used: `List[Nat]`, `Vec[A](n)`. Unlike Go, there is no defined type `type T U`; use a `struct` for a new type.

#### 6.7.1 Type aliases

`type T[P] = E` makes `T` a transparent abbreviation of `E`:

```go
type Set[A Type] = func(A) Prop
type Rel[A Type] = func(A, A) Prop

func univ() Set[Nat] { func(n) { True } }
```

#### 6.7.2 Inductive types

An inductive type is given by its constructors:

```
InductiveType = "inductive" [ Parameters ] [ Expr ] "{" { CtorDecl ";" } "}" .
CtorDecl      = identifier [ TypeParams ] [ Parameters ] [ ":" Expr ] .
```

```go
type Color inductive {
	Red
	Green
	Blue
}

type Tree[A Type] inductive {
	Leaf
	Node(left Tree[A], value A, right Tree[A])
}

type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

type Even inductive(n Nat) Prop {
	Zero            : Even(0)
	Step(h Even(n)) : Even(n + 2)
}
```

- **Indices.** The parameters in parentheses after `inductive` are *indices*. Unlike parameters, they may differ between constructors. `Vec` has type `func[A Type](n Nat) Type`. Indices may be unnamed, as in `inductive(Nat)`.
- **Universe.** The expression before `{` is the type's universe, a header context. If it is omitted, it is the smallest universe, at least `Type`, that holds the constructors' fields: `List[A Type(u)]` is in `Type(u)`. A type is in `Prop` only if `Prop` is written.
- **Constructors.**
  - Each constructor gets the type's parameters as implicit parameters. Its own parameters are its *fields*; their names are keys in composite literals and projections.
  - `: T…` gives the result type. It is required when the type has indices, and is otherwise the type applied to its parameters.
  - Index names of the header are in scope in constructors. A constructor that mentions one gets it as an implicit parameter, as with `var`: `Vec.Cons` gets `[n Nat]`. A constructor may declare implicit parameters of its own in brackets.
- **Namespace.** Constructors live in the type's namespace, `Color.Red`, `Vec.Nil`, so different types may share constructor names. With a known expected type, they may be unqualified (§5.1).
- **Positivity.** The type may occur in its constructors' fields only *strictly positively*, never left of an arrow (§8.4).

<!-- errors -->
```go
type Bad inductive {
	Mk(f func(Bad) Nat) // ERROR "non-positive"
}
```

- **Eliminators.** A type comes with its eliminator `Rec` (§8.4) and the constants derived from it: `CasesOn`, `Below`, `BRecOn`, `NoConfusionType`, `NoConfusion`. A type that eliminates only into `Prop` gets only `CasesOn`. The six names are reserved in every type's namespace.

**Mutual types.** Type declarations that refer to each other form a recursive group (§6.2):

```go
type Rose[A Type] inductive {
	Node(label A, children Forest[A])
}

type Forest[A Type] inductive {
	Nil
	Cons(t Rose[A], rest Forest[A])
}
```

They have the same parameters, but may have different indices. They are in the same universe. Positivity applies to all of them, and each eliminator covers the whole group, so functions on them are usually mutually recursive.

**Nested types.** The types of a group may occur as arguments of another inductive type in their fields, as `List[Tree]`:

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

The elaborator turns a nested group into a mutual one, so the kernel stays the same:

- **Auxiliary types.** Each distinct nested occurrence becomes an auxiliary type of the group: a copy of the occurring type, specialized to its arguments. It is named after the occurring type, in the namespace of the group's first type, with a number if the name is taken: `T.List`, `T.List2`. Fields have the auxiliary types, but messages show them as the occurrences, `List[T]`.
- **Use.** Unqualified constructors resolve through the auxiliary type, so `Node(1, Cons(t, Nil))` and `case Node(_, Cons(t, r)):` work. Recursion over the group is mutual (§6.9), and an auxiliary type may be a receiver type, as above.
- **Conversions.** For an occurrence of `L`, the auxiliary type `X` has the functions `X.ToL` and `X.OfL`, and the theorems `X.ToLOfL` and `X.OfLToL` that they are inverse: `T.List.ToList`, `T.List.OfList`. They are not generated where a field's type depends on an earlier field, or where a field is a function into the group.
- **Limits.** An occurrence may mention only the group's parameters, not a bound variable. The group's types may not appear in an index of the occurring type, nor an occurrence in an index of the group's types. The occurring type must eliminate into every universe. Each limit is an error that names the occurrence.

#### 6.7.3 Structures

A struct is an inductive type with one constructor and no indices, written as in Go. Fields may depend on earlier fields, and a field of propositional type holds a proof:

```
StructType    = "struct" [ Expr ] "{" { FieldDecl ";" } "}" .
FieldDecl     = IdentifierList Expr | EmbeddedField .
EmbeddedField = PatternName [ TypeArgs ] { TypeArgs | "." identifier } .
```

```go
type Pos struct {
	n Nat
	h n > 0 // a proof
}

type Dep[A Type, B func(A) Type] struct {
	fst A
	snd B(fst) // depends on fst
}

func one() Pos { Pos{1, proof { omega }} }
```

- **Construction and access.** Values are composite literals: `Pos{n: 1, h: …}`, or `{1, …}` with a known type. Fields are selected: `p.n`. The constructor is `T.Mk`.
- **Universe.** As for inductive types. A struct is in `Prop` only if `Prop` is written.
- **Not recursive.** A field's type may not mention the struct, nor another type of its group, since fields are projections. A recursive type is an `inductive`. The same holds for interfaces.
- **Equality.** As Go's structs are comparable when their fields are, a struct `T` whose fields that are not proofs have decidable equality gets an instance `T.DecidableEq` of `DecidableEq[T]` (§6.13), so `==` on it works in `if` and `decide`. Each type parameter `A` of `T` gets a parameter `DecidableEq[A]` of the instance. A struct with another field, such as a function, or a field whose type depends on an earlier field, gets none. The instance has priority 0, below declared instances.
- **Embedding.** As in Go, a field given only by a type name is *embedded*: a field named after the type, whose own fields are *promoted*, accessible directly. In composite literals, the embedded value is given under its type name.

```go
type Named struct {
	name String
}

type Item struct {
	Named
	price Nat
}

func apple() Item { Item{Named: {"apple"}, price: 3} }
theorem AppleName() apple.name == "apple" { rfl } // promoted from Named
```

**Common ancestors are merged.** Unlike Go, a structure reached through several embeddings is stored once, as an algebraic hierarchy needs:

```go
type A struct {
	a Nat
}
type B struct {
	A
	b Nat
}
type C struct {
	A
	c Nat
}
type D struct {
	B
	C // shares A with B: only c is stored
}

func d() D { D{B: {A: {1}, b: 2}, c: 3} }
theorem DA() d.a == 1 { rfl }
theorem DC() d.C == C{A: {1}, c: 3} { rfl }
```

- **Same ancestor.** Embedded structures are the same ancestor if they are the same type with the same arguments.
- **Storage.** Embedded fields are laid out in order. The first that contains an ancestor stores it; a later one that overlaps is not stored whole, only its other fields.
- **Selectors.** A merged parent, `d.C` above, is a function that rebuilds it from the fields. A promoted field of the shared ancestor, `d.a`, has one copy, so it is unambiguous.
- **Composite literals.** A merged parent cannot be given whole; its other fields are given by name: `c: 3`.
- **Clashes.** Two different structures may not contribute fields of the same name. That is an error at the declaration.

#### 6.7.4 Interfaces

An interface is a *type class*: a structure whose values, the *instances*, are found by instance resolution (§6.8). Members are written as Go methods, and may also be constants and laws:

```
InterfaceType = "interface" [ Expr ] "{" { MemberDecl ";" } "}" .
MemberDecl    = identifier Signature Expr | IdentifierList Expr | EmbeddedField .
```

```go
type Magma[M Type] interface {
	op(a, b M) M
}

type Monoid[M Type] interface {
	Magma[M]
	one M
	opOne(a M) op(a, one) == a
}
```

- **Members.** `m(params) R` is a field of type `func(params) R`, and `m T` a field of type `T`. An identifier followed by `(`, or by brackets and `(`, starts the first form; so a member whose type starts with `(` is written with `func`. Members may mention earlier members and those of embedded interfaces.
- **Use.** Each member `m` of interface `I` is a package-level name, also available as `I.m`. Its implicit arguments are the interface's parameters, and its instance argument is found by resolution: `op(a, b)` is `Magma.op[M][inst](a, b)`. Laws state earlier members through these names. Two interfaces of a package may not declare members of the same name, but a member reached by embedding is the same member.
- **Embedding.** As for structures, with ancestors merged. An instance of an interface also provides instances of the interfaces it embeds, by projection, and a merged ancestor yields one instance whichever path reaches it. So resolution is coherent.
- **Constraints.** Interfaces constrain bracket parameters: `[M Monoid]` (§5.3).

### 6.8 Instances

Unlike in Go, a type does not satisfy an interface by having the right methods. An instance is declared, since laws need proofs:

```
InstanceDecl = "instance" identifier [ TypeParams ] Expr LiteralValue .
```

<!-- continue -->
```go
instance NatMul Monoid[Nat] {
	Magma: {op: func(a, b) { a * b }},
	one:   1,
	opOne: proof { intro a; show a * 1 == a; omega },
}

var [M Monoid]

theorem OpOne2(a M) op(op(a, one), one) == a {
	rewrite opOne, opOne
}

theorem NatOp() op(2, 3) == 6 { rfl } // resolves Magma[Nat] through NatMul
```

- **Type.** After the name and bracket parameters comes the instance's type, a class applied to arguments, in a header context. The literal gives the members.
- **Classes with several constructors.** An inductive type marked `@class` (§6.10), such as `Decidable`, is a class too. An instance of it has a literal of one element, the value: `instance DecTrue Decidable[True] { IsTrue(True.Intro) }`.
- **Name.** The name is required; without it, `instance X[A] …` would be ambiguous. An instance can be used by name, as a value or as a keyed bracket argument.
- **Parameters.** An instance has bracket parameters only. Instance parameters among them, as `[A Monoid]`, are resolved recursively.
- **Candidates.** Resolution considers the instances of the package and of every package it imports, directly or not, and the instances derived from them by embedding. Instances are checked before the declarations that do not depend on them, so an instance may be used before it is declared. Among themselves, instances are checked in source order, except that one whose declarations use the class of another instance of the package, as through an operator, is checked after it, unless that makes a cycle.
- **Search.** Resolution is a depth-first search with backtracking, to a depth of 32. Instance parameters in scope come before declared instances. A problem waits until the class's arguments are known, at the latest until the end of the declaration.

**Order.** Of several matching candidates, the first in this order is used, independent of source order:

1. **Priority**, from `@priority(n)` (§6.10). Higher first; the default is 100.
2. **Declared before derived.** Every declared instance of a priority before one obtained from it by embedding, so a package that declares `Preorder[Int]`, embedding `LE[Int]`, still resolves `LE[Int]` to the prelude's instance.
3. **Specificity.** An instance whose type is a strict special case of another's comes first: `Monoid[List[Nat]]` before `[A Monoid] Monoid[List[A]]`.
4. **Downstream first.** An instance of the package comes before an imported one, and one of a package before one of a package it imports.

![The order of instance resolution.](figures/resolution.svg)

**Ambiguity.** Candidates may remain unordered: same priority, neither more specific, neither package downstream of the other.

- **In one package**, two declared instances that can match the same goal this way are an error at the later one. Remove one, or change a priority. Derived instances are not checked.
- **In unrelated packages**, the error is at the resolution, and names both. Declare an instance in the current package that refers to the intended one, or pass it as a keyed argument.

Choosing an instance never affects soundness: a wrong choice can only cause a type error.

### 6.9 Recursion and termination

Every function and theorem terminates; there are no partial functions. A recursive declaration is accepted in one of two ways.

**Structural recursion** is the default. Every recursive call passes, for one parameter, a value structurally smaller than it: a variable bound by a constructor pattern in a `switch` on that parameter, at any depth. This includes the `p` of a pattern `p + k`, and the variables of `cases` and `induction` clauses (§7.5) in theorems.

- **Which parameter.** The checker tries each in turn, and reports those it tried. The parameter has an inductive type whose indices are other parameters. Leading parameters that every call passes unchanged are *fixed*: they cannot decrease, and the decreasing parameter's type may mention only them.
- **Smaller values.** An argument is smaller if it is definitionally equal to such a variable: in `case k + 2:`, both `f(k)` and `f(k + 1)` are calls on smaller values.
- **Compilation.** Through `T.BRecOn` (§8.4).
- **Recursion on proofs.** An inductive predicate has no `BRecOn`. A theorem may still recurse on a proof of a predicate, through `T.Rec`: each case of its `switch` on the proof is a minor premise, and a call on a recursive field is that field's induction hypothesis. So only immediate subproofs may be recursed on. Two theorems of a group may not recurse on proofs of one type.
- **Mutual groups.** Every member recurses on a type of the same inductive group, and the members share their universe levels.

```go
type Ev inductive(n Nat) Prop {
	Zero          : Ev(0)
	Step(h Ev(n)) : Ev(n + 2)
}

theorem (h Ev(n)) Double[n Nat]() exists(k Nat) n == 2 * k {
	cases h {
	case Zero: exists 0
	case Step(h1):
		k, hk := h1.Double() // recursion on the subproof h1
		exists k + 1
		omega
	}
}
```

**Well-founded recursion.** A `decreasing` clause after the result type gives a *measure*, which every recursive call makes smaller:

```
Decreasing = "decreasing" Expr [ ProofExpr ] .
```

```go
func gcd(a, b Nat) Nat decreasing b {
	if h := b == 0 { a } else { gcd(b, a%b) }
}

func ack(m, n Nat) Nat decreasing {m, n} {
	switch m, n {
	case 0, _:         n + 1
	case k + 1, 0:     ack(k, 1)
	case k + 1, j + 1: ack(k, ack(k+1, j))
	}
}
```

- **Measures.** A measure is a `Nat`, ordered by `<`; a tuple of measures `{a, b, …}`, ordered lexicographically; or a value of a type with a `WellFoundedRelation` instance, ordered by its relation.
- **Obligations.** Each call gives an obligation: the measure of its arguments is smaller than that of the parameters. The hypotheses in scope at the call may be used, such as `h` of `if h := …`, and the refinements of a `switch`. Above, the obligation is `a % b < b`, with `h` proving `!(b == 0)`.
- **The default proof** of an obligation tries, in order: a hypothesis; a computation to true; `n < n + 1`, and `a < b + 1` from `a < b`; the constructors of the lexicographic order; and `omega` (§7.8), with the hypotheses in scope and `x % y < y` for each remainder by a variable `y` that `omega` proves positive.
- **An explicit proof**, the `proof { … }` after the measure, is run on each obligation instead.
- **Proof terms.** A large proof of an obligation becomes an auxiliary theorem `f._decreasing1`, …, so that evaluation does not copy it.
- **Compilation.** Through `WellFounded.Fix`, with the parameters packed in `PSigma`s and ordered by the inverse image of the measure's order (§8.6).
- **Mutual recursion.** In a group, either every call is structural, or every member has a `decreasing` clause with measures of one type. The members' parameters are then packed in a `PSum`, and their results are in one universe.
- **Unseen calls.** A group is split by the calls its bodies make after elaboration. Declarations that the order joined only by an unresolved method selector (§6.2) are not recursive.

### 6.10 Attributes

```
Attribute = attribute [ Arguments ] .
```

Attributes precede a declaration, on their own lines or on its line:

| Attribute | Applies to | Meaning |
|:---|:---|:---|
| `@simp` | theorem | adds the theorem to the default `simp` set (§7.8) |
| `@auto` | theorem, inductive type | adds the theorem, or the constructors of the type, to the hints of `auto` (§7.8) |
| `@forward` | theorem, axiom | adds it to the rules of `saturate` (§7.8); its conclusion may not be `exists` |
| `@priority(n)` | instance | the instance's priority in resolution (§6.8) |
| `@class` | inductive type | makes the type a class with several constructors, as `Decidable` |
| `@derive(C, …)` | inductive type, structure | declares instances of the classes `C`, generated by the elaborator |

- **`@simp` rules.** After its parameters and hypotheses, the statement of a `@simp` theorem is an equation `a == b`, an equivalence `p <-> q`, a negation `!p` (used as `p <-> False`), or another proposition `p` (used as `p <-> True`). Its left side is not a parameter. A package's set holds its own `@simp` theorems, those of the packages it imports, directly or not, and the prelude's. A package's `@simp` theorems are checked before its other declarations, except those they use, so `simp` sees them wherever it runs; among themselves they are checked in source order.
- **`@auto` hints.** A package's hints are its own `@auto` declarations and those of the packages it imports, directly or not. `auto` applies them as it applies the lemmas listed in the call.
- **Deriving.** `@derive` takes the names of classes, and declares an instance `T.C` of each for the type `T`. The elaborator generates its definition as Goproof code and elaborates it as the user's, so the kernel checks it. A parameter `A` of `T`, and each field's type, must have an instance of the class, which the generated instance takes as an instance argument. The classes are:
  - `DecidableEq`: a method `T.DecEq(a, b)`, a `switch` on both values with a case per pair of constructors, and the instance of it. Equal constructors compare their fields in order, except proofs, and recursive fields call `DecEq` itself, by structural recursion. Structures have an instance without `@derive` (§6.7.3); `@derive` replaces it.
  - `Inhabited`: the first constructor whose fields all have a `Default`, applied to them. Instances of `Inhabited` for the type parameters are required only if that constructor needs them: `List[A]` is inhabited by `Nil` for every `A`.
- **Limits.** Deriving fails, with an error at the class's name, for a type with indices, a field without the class (a function field has no decidable equality), a field whose type nests the type itself, as `List[T]`, and a type with no constructor whose fields have values.
- An unknown attribute is an error, and so is an attribute on a declaration it does not apply to, and a class that `@derive` does not know.

```go
@derive(DecidableEq, Inhabited)
type Color inductive {
	Red
	Green
	Blue
}

theorem Distinct() Color.Red != Color.Blue { decide }
```

```go
func sq(n Nat) Nat { n * n }

@simp
theorem SqZero() sq(0) == 0 { rfl }

theorem UseSq(m Nat) sq(0) + m == m { simp }
```

### 6.11 Directives

```
Directive = directive Expr .
```

Directives are commands to the checker. They add nothing, and variables (§6.4) are not in scope in them. They run after the package has been checked, in file order, and print to standard output. A directive that fails is an error.

| Directive | Effect |
|:---|:---|
| `#check e` | prints the type of `e`. For the bare name of a declaration, its signature, with its implicit and level parameters. Undetermined implicit arguments are printed as `?A`, after their parameters. |
| `#reduce e` | prints the normal form of `e`, by kernel reduction |
| `#eval e` | like `#reduce`, for closed terms of data types such as `Nat`, `Int`, `Bool`, `List`, `Char`, or `String`, printed as values. Lists are printed as list literals, `{a, b, c}`, and the rationals of `std/rat` as fractions, `5/6`. |
| `#print name` | prints the declaration `name` |
| `#axioms name` | lists the axioms `name` depends on, `sorry` included |

```go
func half(n Nat) Nat {
	switch n {
	case k + 2: half(k) + 1
	default:    0
	}
}

#eval half(7)                        // 3
#check half                          // half(n Nat) Nat
#check half.Eq3                      // half.Eq3[k Nat]() half(k + 2) == half(k) + 1
#reduce List.Cons(half(4), List.Nil) // List.Cons(2, List.Nil)
#eval List.Cons(half(4), List.Nil)   // {2}
#axioms half.Eq3                     // half.Eq3 depends on no axioms
```

### 6.12 Grammar summary

```
SourceFile    = PackageClause ";" { ImportDecl ";" } { TopLevelDecl ";" } .
TopLevelDecl  = { Attribute [ ";" ] } Declaration | Directive .
Declaration   = VarDecl | FuncDecl | TheoremDecl | AxiomDecl | TypeDecl | InstanceDecl .

VarDecl       = "var" ( VarSpec | "(" { VarSpec ";" } ")" ) .
FuncDecl      = "func" [ Receiver ] identifier Signature Expr [ Decreasing ] Block .
TheoremDecl   = "theorem" [ Receiver ] identifier Signature Expr [ Decreasing ] TacticBlock .
AxiomDecl     = "axiom" [ Receiver ] identifier Signature Expr .
TypeDecl      = "type" identifier [ TypeParams ] TypeSpec .
InstanceDecl  = "instance" identifier [ TypeParams ] Expr LiteralValue .

TypeSpec      = "=" Expr | InductiveType | StructType | InterfaceType .
InductiveType = "inductive" [ Parameters ] [ Expr ] "{" { CtorDecl ";" } "}" .
StructType    = "struct" [ Expr ] "{" { FieldDecl ";" } "}" .
InterfaceType = "interface" [ Expr ] "{" { MemberDecl ";" } "}" .
```

### 6.13 Predeclared names

A *universe block* encloses all packages. It holds the declarations of the prelude, `std/prelude`, which every package sees without importing it. A package-level declaration may shadow a predeclared name. The capitalization rule (§6.3) does not apply to them, so the Boolean constructors are `true` and `false`, as in Go.

| Names | Meaning |
|:---|:---|
| `True` (constructor `Intro`), `False` | the true and the false proposition |
| `Eq` (constructor `Refl`; methods `Symm`, `Trans`), `CongrArg` | equality, `==` |
| `HEq` (constructor `Refl`; method `ToEq`), `Cast`, `HEqCast` | heterogeneous equality, for dependent fields and `switch` |
| `And` (fields `left`, `right`), `Or` (constructors `Inl`, `Inr`), `Not`, `Iff` (fields `mp`, `mpr`) | the connectives `&&`, `\|\|`, `!`, `<->` |
| `Exists` (constructor `Intro`) | `exists` |
| `Nonempty`, `Inhabited` (class; method `Default`), `Decidable` (class; constructors `IsFalse`, `IsTrue`) | inhabitedness, a default value, and decidability |
| `DecidableEq` (method `decEq`), `DecOfIff` | types with decidable equality, and decisions of equivalent propositions |
| `Bool` (`false`, `true`), `and`, `or`, `not`, `decide` | Booleans |
| `Nat` (`Zero`, `Succ`; methods `Max`, `Min`) | natural numbers |
| `Int` (`OfNat`, `NegSucc`; methods `Neg`, `Add`, `Sub`, `Mul`), `NonNeg` | integers: `OfNat(n)` is `n`, `NegSucc(n)` is `-(n + 1)`. `a <= b` is `NonNeg(b - a)`, and `a < b` is `a + 1 <= b` |
| `List` (`Nil`, `Cons`) | lists |
| `Char` (`OfNat`, field `val`), `String` (field `data`, a `List[Char]`) | characters and strings |
| `Prod` (fields `fst`, `snd`), `Sigma`, `PSigma`, `PSum`, `ULift`, `PUnit`, `PProd`, `Quot` | pairs, dependent pairs, sums, universe lifting, units, quotients |
| `Add`, `Sub`, `Mul`, `Div`, `Mod`, `Pow`, `Neg`, `LT`, `LE`, `BitAnd`, `BitOr`, `BitXor`, `Complement`, `ShiftLeft`, `ShiftRight`, `OfNat` | the classes of operators and numerals (§5.7, §5.8) |
| `Coe`, `Index`, `Trans`, `WellFoundedRelation` | the classes of coercions (§5.6), index notation, `calc` (§7.6), and measures (§6.9) |
| `Ite`, `Dite`, `SorryAx` | the targets of `if` and `sorry` (§8.5) |
| `IfPos`, `IfNeg`, `DitePos`, `DiteNeg`, `IteSame` (`@simp`), `IteCases` | the branches of `if`, for `simp` (§7.8) and by cases |
| `Acc`, `WellFounded`, `InvImage`, `Lex`, `NatLtWf` | well-founded recursion, with no axioms, so it computes |
| `CommSemiring`, `CommRing`, `Field` (method `Inv`), `LinearOrderedField` | the algebraic classes of `ring` and `linarith` (§7.8), on types in `Type`, over the classes of operators and numerals; their laws are members, as `AddComm`, `MulAssoc`, `LeftDistrib`, `ZeroMul`, `OfNatSucc` (numerals are sums of ones), `PowSucc`, and `AddNeg` |
| `AddZero`, `MulOne`, `MulZero`, `AddMul`, `AddLeftComm`, `MulLeftComm`, `NegAdd`, `NegNeg`, `NegAddDist`, `MulNeg`, `NegMul`, `SubZero`, `OfNatAdd`, `OfNatMul` | laws that follow from them, in every commutative semiring or ring |
| `Funext`, `ForallCongr`, `ExistsCongr` | function extensionality, and the congruences of `simp` under binders (§7.8) |

**Instances.** The prelude has instances for:

- **`Nat`**: arithmetic, order, numerals, and measures, with decidable `==`, `<`, `<=`, and `CommSemiring`;
- **`Int`**: arithmetic, order, numerals, decidable comparisons, the coercion from `Nat`, and `CommRing`;
- **`Bool`**: the bitwise operators and decidable equality;
- **`Inhabited`**: `Nat`, `Int`, `Bool`, `Char`, `String`, `List[A]`, `Prop`, functions into an inhabited type, and `Prod[A, B]` when `A` and `B` have it;
- **`Prod`**: lexicographic measures;
- **`DecidableEq`**: `Nat`, `Int`, `Bool`, `Char`, `String`, and `List[A]` and `Prod[A, B]` when `A` and `B` have it;
- **`Decidable`**: `Bool` conditions, the connectives of decidable propositions, `True`, `False`, and `a == b` at a type with `DecidableEq`;
- **`Trans`**: `==` with any relation, and `<`, `<=` on `Nat` and `Int` with each other.

The prelude also holds the laws of `Nat` and `Int`, as methods (`n.AddComm(m)`), and the library of automation (§7.8). It uses no axioms, except `Funext`, which follows from `Quot.Sound` (§8.7). Other packages of the standard library are imported (§9).

## 7. Tactics

A tactic proof is a script that builds a proof term step by step. Tactics transform a *proof state* until nothing is left to prove. The kernel then checks the term like any other (§8), so a bug in a tactic can make a proof fail, but never make a false statement provable.

### 7.1 Proof state

The proof state is a list of *goals*. A goal has a *local context*, the variables and hypotheses available, and a *target*, the type of the term still to build. The first goal is the *main goal*; tactics work on it unless stated otherwise.

![Goals before and after constructor and cases.](figures/goals.svg)

- **Start.** A tactic block starts with one goal: the theorem's statement, or the expected type of `proof { … }`, with the parameters in the context.
- **Success.** The block succeeds when every goal is closed.
- **Errors.** Goals left at the end of a block are an error that lists them. A tactic run with no goals is an error. A tactic that fails is an error that shows the goals at that point, and the declaration is rejected.

Goals are displayed one hypothesis per line, name and type, a let-bound one with its value after `=`, then the target after `|-`. In a diagnostic, each line is a note:

```
proof.gp:13:20: error: rfl: add(0, Nat.Succ(k)) and Nat.Succ(k) are not definitionally equal
proof.gp:13:20: note: k Nat
proof.gp:13:20: note: ih add(0, k) == k
proof.gp:13:20: note: |- add(0, Nat.Succ(k)) == Nat.Succ(k)
```

### 7.2 Tactic blocks

```
TacticBlock = "{" TacticSeq "}" .
TacticSeq   = [ Tactic { ";" Tactic } [ ";" ] ] .
```

Tactic blocks are the bodies of theorems (§6.6) and of proof expressions (§5.13). Tactics are separated by newlines or `;` (§4.3): `unfold add; rewrite ih` is two tactics.

Tactic names, and the words `as`, `at`, `generalizing`, `only`, and `using`, are identifiers, recognized as tactic syntax only at their positions. A line `names := e` is always a local definition (§7.3).

### 7.3 Local definitions

The local definitions of blocks (§5.10) are tactics too. They add to the context of the main goal, and take the place of Lean's `have`, `let`, and `obtain`:

```go
theorem Loc(a, b Nat, h a == b) b == a {
	h2 := Eq.Symm(h)   // type inferred
	var h3 b == a = h2 // type given
	exact h3
}

theorem Split(p func(Nat) Prop, h exists(n Nat) p(n) && n > 0) exists(n Nat) p(n) {
	n, hp, hn := h // destructuring
	exists n
	exact hp
}
```

- **Proofs.** A definition of a proof adds a hypothesis; its value is forgotten.
- **Other terms.** A definition of any other term adds a `let`, whose value stays visible.
- **Destructuring** replaces the main goal with one in which the parts are named. It is case analysis (§7.5), so an existential is taken apart only when the target is a proposition. A local destructured by name leaves the context, as with `cases`: what depends on it sees the parts instead.
- **The rest.** `a, b, ... := e` takes `e` apart all the way. The names go to the components along nested `&&` and `exists`, after unfolding, in order. What remains is taken apart into its conjunctions and existentials, at every depth. A witness keeps the name of its bound variable, with primes if it is taken, and the other parts are named `h1`, `h2`, … in order, skipping names in the context. Nothing is inaccessible: the names show in the goals. A value with nothing to take apart is named by the first name, and more names are an error. Together with `...` in calls (§5.6), this states a construction without naming its facts:

```go
axiom Pt() Type

axiom Mid(a, b Pt, h a != b) exists(m Pt) m != a && m != b

theorem Third(a, b Pt, h a != b) exists(m Pt) m != b {
	m, ... := Mid(a, b, ...) // h1: m != a, h2: m != b
	exists m
	exact h2
}
```

### 7.4 Basic tactics

Each tactic is given with its syntax, its effect on the main goal, and when it fails.

**`intro`**: `intro x, y, {z, hz}`

- **Effect.** Moves the target's leading parameters into the context, under the given names. The target is a function type, `forall`, `->`, or `!P`, which is `P -> False`. A pattern `{…}` destructures as it introduces. With no names, all leading parameters are introduced, with their names in the target. A name already in the context gets primes: `x'`.
- **Fails if** the target, after unfolding definitions, has fewer parameters than names.

```go
theorem I1(a, b Prop) a && b -> b && a {
	intro {ha, hb}
	exact {hb, ha}
}
```

**`exact`**: `exact e`

- **Effect.** Closes the goal with `e`, elaborated at the target type.
- **Fails if** `e` has another type, or a hole in it is not inferred.

**`apply`**: `apply e`

- **Effect.** The type of `e` is a function type whose final result matches the target. `apply` unifies them, and the explicit arguments that unification leaves open become new goals, in order, followed by the holes `_` written in `e` that it leaves open: `apply f(a, _, h)`.
- **Fails if** no number of arguments makes the result match, or an implicit argument stays undetermined.

```go
theorem Ap(a, b, c Prop, f a -> b, g b -> c, ha a) c {
	apply g
	apply f
	exact ha
}
```

**`rfl`**: `rfl`

- **Effect.** Closes `a == b` or `a <-> b` when `a` and `b` are definitionally equal.
- **Fails if** they are not.

**`rewrite`**: `rewrite h1, <-h2` and `rewrite h at h3, h4`

- **Effect.** Each rule is an equation `a == b`, an equivalence `a <-> b`, or a lemma ending in one, whose parameters are filled in by the first match. The rule replaces every occurrence of `a` with `b`, or of `b` with `a` with `<-`. Rules apply in order, to the target, or to the locations after `at` (§7.8). Then `rewrite` tries `rfl`.
- **Matching.** The first match is found among the subterms, outermost first. A subterm matches if it has the head of `a`, with as many arguments, and its arguments unify with `a`'s without unfolding definitions, as Lean's `rw` does. Two exceptions unfold: a class member at a known instance, as `a + b` on `Int` is `Int.Add(a, b)`; and a call of a structurally recursive function whose arguments select one of its equations (§8.6), which takes that step, as `compile(Plus(a, b), c)` is `compile(a, compile(b, c))`. A projection `p.f` matches only the same projection of a value that matches `p`. A candidate that unifies only by postponing a problem is no match. All occurrences of the match are replaced. `simp` matches its rules the same way.
- **Equivalences** are turned into equations by the axiom `Propext` of `std/logic` (§8.7), which must be in the environment: import `std/logic`, or `_ "std/logic"` if nothing else of it is used.
- **Fails if** the left side does not occur, or replacing it makes the goal ill-typed.

```go
import _ "std/logic"

theorem Rw(a, b Nat, h a == b, h2 a > 0) b > 0 {
	rewrite h at h2
	exact h2
}

theorem RwIff(p, q Prop, h p <-> q, hq q) p {
	rewrite h
	exact hq
}
```

**`show`**: `show P`

- **Effect.** Replaces the target with `P`, which is definitionally equal to it: to unfold a definition, or to state the goal.
- **Fails if** `P` is not definitionally equal to the target.

**`constructor`**: `constructor`

- **Effect.** For an inductive target, applies the first constructor whose result matches, as `apply` does. `A && B` leaves `A` and `B`; `A <-> B` leaves both directions.
- **Fails if** no constructor matches.

**`left`, `right`**

- **Effect.** For an inductive type with two constructors, as `A || B`, applies the first or the second.
- **Fails if** the target is not such a type.

**`exists`**: `exists e1, e2`

- **Effect.** For `exists(x A, y B) P(x, y)`, gives the witnesses, leaves `P(e1, e2)`, and tries `rfl`.
- **Fails if** there are more witnesses than quantifiers, or a witness has the wrong type.

```go
theorem Ex() exists(n Nat) n + n == 4 {
	exists 2
}
```

**`assumption`**

- **Effect.** Closes the goal with a hypothesis whose type is definitionally equal to the target.
- **Fails if** there is none.

**`contradiction`**

- **Effect.** Closes the goal if the context is contradictory, after unfolding definitions: it has a proof of `False`; proofs of `P` and `!P`; a proof of `a != a`; an equation between different constructors, such as `Zero == Succ(n)`; or one between different `Nat` literals, such as `7 == 4`.
- **Fails if** it finds none.

**`exfalso`**

- **Effect.** Replaces the target with `False`. It never fails.

**`unfold`**: `unfold f, List.Append` and `unfold f at h`

- **Effect.** Replaces the named definitions with their bodies, in the target or the named hypotheses, in the order given, so a later name may unfold what an earlier one exposed. A recursive function unfolds by one step, by its equations (§8.6): only occurrences whose arguments select a case. `unfold add` turns `add(m, Succ(k))` into `Succ(add(m, k))`, but leaves `add(Succ(k), m)`.
- **Fails if** none of the names occurs.

**`revert`**: `revert x, h`

- **Effect.** Moves the named variables and hypotheses back into the target as parameters, with the hypotheses that depend on them. It is the inverse of `intro`.
- **Fails if** a name is not in the context.

**`clear`**: `clear h1, h2`

- **Effect.** Removes the named variables and hypotheses from the context.
- **Fails if** a name is not in the context, or something left in the context or the target depends on it.

**`rename`**: `rename x as y`

- **Effect.** Renames a variable or hypothesis of the context; the target and the other hypotheses show the new name.
- **Fails if** `x` is not in the context, or `y` already is.

**`specialize`**: `specialize h(a, b)`

- **Effect.** Replaces the hypothesis `h`, a function or a `forall`, with its application `h(a, b)`, under the same name. Implicit arguments are inferred as in any call.
- **Fails if** `h` is not a hypothesis of the context, or the application is ill-typed.

```go
theorem Sp(p func(Nat) Prop, h forall(n Nat) p(n)) p(3) {
	specialize h(3)
	exact h
}
```

**`generalize`**: `generalize e == x` and `generalize e == x as h`

- **Effect.** Replaces every occurrence of the term `e` in the target with a new variable `x` of its type. With `as`, adds the hypothesis `h e == x`.
- **Fails if** `e` does not occur in the target, `x` is already in the context, or the target with `x` in place of `e` is ill-typed.

**`subst`**: `subst h` and `subst x`

- **Effect.** `h` is a hypothesis `x == e` or `e == x`, where `x` is a local variable that does not occur in `e`. Replaces `x` with `e` in the target and the context, and removes `x` and `h`. With a variable `x`, the first such hypothesis about `x` is used. With `e == x`, the goal may mention `h` too, which becomes `Eq.Refl(e)`; with `x == e`, it may not.
- **Fails if** neither side of `h` is such a variable, with `subst x` no hypothesis is an equation about `x`, or the goal mentions `h` when `h` is `x == e`.

```go
theorem Sb(a, b Nat, h a == b + 1) a > b {
	subst h
	omega
}
```

**`injection`**: `injection h` and `injection h as h1, h2`

- **Effect.** `h` is an equation between two applications of a constructor, `C(a1, …, an) == C(b1, …, bn)`. Adds the equations of the fields, `a1 == b1`, …, as `C`'s `NoConfusion` gives them (§8.4): heterogeneous (`HEq`) for a field whose type depends on an earlier one. They are named by `as`, in order, else after `h`, with primes. Trivial equations are dropped. An equation between different constructors closes the goal, as `contradiction` does.
- **Fails if** `h` is not an equation between constructor applications.

```go
theorem Inj(m, n Nat, h Nat.Succ(m) == Nat.Succ(n)) m == n {
	injection h as hmn
	exact hmn
}
```

**`funext`**: `funext x, y`

- **Effect.** For a target `f == g` between functions, introduces the arguments as `x` and `y`, and leaves `f(x, y) == g(x, y)`. With no names, one argument is introduced, named after the parameter. The proof uses the prelude's `Funext`, which depends on `Quot.Sound` (§8.7).
- **Fails if** the target is not an equation between functions of at least as many parameters as names, or `std/logic` is not in the environment.

```go
import _ "std/logic"

theorem Fx(f, g func(Nat) Nat, h forall(x Nat) f(x) == g(x)) f == g {
	funext x
	exact h(x)
}
```

**`trace`**

- **Effect.** Reports the proof state as a note at its position, `trace: 2 goals`, with the goals in the form of §7.1 as further notes, or `trace: no goals`. It changes nothing and never fails, even with no goals left. A package with a note is not cached (§6.1), so the note appears at every check.

**`sorry`**

- **Effect.** Closes the goal without proof. The declaration is accepted with a warning, and is not proved (§8.7).

### 7.5 Case analysis and induction

```
CasesTactic     = "cases" Expr [ CaseBlock ] .
IfTactic        = "if" [ identifier ":=" ] Expr TacticBlock "else" ( IfTactic | TacticBlock ) .
InductionTactic = "induction" identifier [ "using" Expr ] [ "generalizing" IdentifierList ] [ CaseBlock ] .
CaseBlock       = "{" { TacticCase } "}" .
TacticCase      = ( "case" identifier [ "(" [ IdentifierList ] ")" ] | "default" ) ":" TacticSeq .
```

```go
theorem Cs(a, b Prop, h a || b) b || a {
	cases h {
	case Inl(ha): right; exact ha
	case Inr(hb): left; exact hb
	}
}

theorem Ind(n Nat) 0 + n == n {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): omega
	}
}
```

**`cases e`** splits the main goal by the constructors of `e`'s type, an inductive type. `e` is a variable, a hypothesis, or any term. There is one goal per constructor that can build `e`.

- **Indices.** Constructors that the indices rule out are left out: `cases` on a proof of `Even(1)` leaves no goals.
- **Substitution.** In each goal, `e` is replaced by the constructor applied to new variables, and equations between indices are solved, as in `switch` (§5.11).
- **Terms.** A term that is not a variable is first generalized: its occurrences in the target are replaced by a new variable.
- **Locals.** A local taken apart leaves the context, and its name is free for the new variables. What depends on it sees the constructor application instead.
- **Fails if** the type of `e` is not inductive, or is a proposition while the target is not.

**`if h := c { … } else { … }`** splits the main goal on a decidable proposition `c`, as `if` does in terms (§5.11). The first block proves the target with `h c` in the context, the second with `h !c`; each must close its goal. It is `cases` on the instance of `Decidable[c]`, with the cases `IsTrue(h)` and `IsFalse(h)`, so it needs no axiom. Without `h :=`, the hypothesis has no name. `else if` chains splits.

- **Fails if** `c` is not a proposition with an instance of `Decidable`.

```go
theorem MaxGe(a, b Nat) a <= (if a <= b { b } else { a }) {
	if h := a <= b {
		simp h
	} else {
		simp h
	}
}
```

**`induction x`** is `cases x` that also adds, for each recursive field, an *induction hypothesis*: the target with `x` replaced by the field.

- **Variable.** `x` is a local variable of an inductive type whose indices are distinct variables. The indices, and the hypotheses that depend on `x`, are generalized with it. `x` may be a proof of an inductive predicate.
- **`generalizing m`** reverts `m` first, so that the induction hypothesis holds for every `m`. In each goal, the reverted names are introduced again.
- **Fails if** `x` is not a local variable of an inductive type.

**`induction x using r`** uses the eliminator `r` instead of the type's own. The result of `r`'s type is `motive(x)`, where `motive`, a function of `x` to a proposition or a type, and `x`, the major premise, are its parameters; the other explicit parameters are the *cases*. The motive is the target with `x` abstracted, the major premise is `x`, and other implicit parameters are inferred. Each case is a goal, named after its parameter in a case block, whose own parameters are the new variables. `x` need not be of an inductive type.

- **Fails if** `r` has no such form, or its major premise does not have the type of `x`.

```go
// Strong induction on Nat, as an eliminator.
theorem StrongRec[motive func(n Nat) Prop](step forall(n Nat) (forall(m Nat) m < n -> motive(m)) -> motive(n), n Nat) motive(n) {
	exact WellFounded.Fix[C: motive](NatLtWf(), step, n)
}

theorem Pos(n Nat) n == 0 || n >= 1 {
	induction n using StrongRec {
	case step(n, ih): omega
	}
}
```

**Case blocks.** With a case block, each constructor has a clause, which must close its goal.

- **Names.** A clause names the constructor, and the new variables: the fields in order, then the induction hypotheses. Implicit fields are not named. `_` leaves one unnamed. Clauses may come in any order.
- **`default:`** handles the constructors not listed.
- **Errors.** A constructor that no clause covers is an error, as is a clause for an impossible constructor.

**Without a case block,** the goals are left in constructor order, with variables named after the fields, and induction hypotheses named `ih`, with primes as needed.

### 7.6 Calculations

`calc` proves a goal by a chain of relations:

```
CalcTactic = "calc" "{" { CalcStep ";" } "}" .
CalcStep   = Expr ":" Expr .
```

```go
theorem Cl(a, b Nat, h1 a <= b, h2 b < 10) a < 11 {
	calc {
		a <= b  : h1
		_ < 10  : h2
		_ <= 11 : proof { omega }
	}
}
```

- **Steps.** Each step is a relation, `:`, and its proof, a term or `proof { … }`. After the first step, `_` is the previous right side.
- **Chaining.** Steps `r(a, b)` and `s(b, c)` combine by an instance of `Trans[A, r, s, t]`, giving `t(a, c)`. The prelude chains `==` with any relation, on either side, and `<` and `<=` on `Nat` and `Int` with each other: `<=` then `<` gives `<`.
- **Result.** The chain proves the first left side related to the last right side, which closes the goal.
- **Fails if** a step's proof has the wrong type, two relations do not chain, or the result does not match the target.

### 7.7 Structuring and combinators

The combinators reuse Go's block structure:

| Form | Effect | Fails if |
|:---|:---|:---|
| `{ tactics }` | focuses on the main goal: the others are hidden, and the block must close it | the block fails, or leaves goals |
| `try { tactics }` | runs the block; if it fails, restores the state | never |
| `try { t1 } else { t2 }` | runs `t1`; if it fails, restores the state and runs `t2`. `else try` chains more | the last alternative fails |
| `for { tactics }` | runs the block until it fails or changes nothing, maybe zero times | never |
| `all { tactics }` | runs the block on every goal, in order | the block fails on a goal |

```
FocusTactic = TacticBlock .
TryTactic   = "try" TacticBlock [ "else" ( TryTactic | TacticBlock ) ] .
ForTactic   = "for" TacticBlock .
AllTactic   = "all" TacticBlock .
```

```go
theorem Ctor(a, b Prop, ha a, hb b) a && b {
	constructor
	{ exact ha }
	{ exact hb }
}

theorem Al(a, b Prop, ha a, hb b) a && b && a {
	constructor
	all { try { assumption } else { constructor; all { assumption } } }
}
```

### 7.8 Automation

These tactics search for proofs. Like all tactics, they only build terms for the kernel.

```
SimpTactic   = ( "simp" | "simp?" ) [ "only" ] [ SimpArg { "," SimpArg } ] [ Location ] .
SimpArg      = "*" | Expr .
Location     = "at" ( "*" | LocationItem { "," LocationItem } ) .
LocationItem = identifier | "|-" .
AutoTactic   = "auto" [ "(" AutoOption { "," AutoOption } [ "," ] ")" ] [ ExprList ] .
SaturateTactic = "saturate" [ "(" AutoOption { "," AutoOption } [ "," ] ")" ] [ ExprList ] .
AutoOption   = identifier ":" Expr .
```

**Locations.** `simp`, `rewrite`, and `unfold` work on the target, or on the locations after `at`: named hypotheses, and `|-` for the target, as in `simp at h, |-`. `at *` is every hypothesis and the target; it skips the hypotheses it cannot change, and fails only if it changes nothing. `|-` is written without a space.

**`simp`**: `simp`, `simp f, h`, `simp only f, h`, `simp at h`, `simp *`, `simp?`

- **Effect.** Rewrites the target with the default `simp` set (§6.10) and the listed definitions and lemmas, until nothing changes, then closes it if it became trivial. `only` uses just the listed ones. `at h` rewrites hypothesis `h`, and `at *` every location. A listed definition is used through its equations (§8.6).
- **`*`** among the listed items adds every hypothesis in scope that can serve as a rule, as Lean's `simp [*]`. A hypothesis is not used to rewrite itself.
- **`simp?`** works as `simp`, and adds a note with a call `simp only …` that proves the goal as well: the rules that rewrote something, definitions and lemmas by the names the call can use, then hypotheses. `simp?` is one token; `?` is otherwise not a token (§4.6).
- **Terms** are rewritten bottom-up with `==` rules, combined by `CongrArg`, in the arguments of applications that are not types, proofs, instances, or dependent.
- **Propositions** are rewritten with `<->` rules, through `&&`, `||`, `!`, `->`, `<->`, and through `==` by rewriting its sides. So `simp` needs no axiom. It does not rewrite in a proposition used as a term.
- **Binders.** The bodies of `forall` and `exists` are rewritten with the bound variable as a local, by the prelude's `ForallCongr` and `ExistsCongr`, with no axiom; the antecedent of an implication in the body, as `n > 0` in `forall(n Nat) n > 0 -> p(n)`, serves conditional rules in its consequent. A quantifier whose body became `True` or `False` is simplified, as `exists(x A) False` to `False`. The body of a function literal is rewritten by `Funext`, which depends on `Quot.Sound` (§8.7): `#axioms` reports it for these proofs, and only for these. Types of binders are not rewritten.
- **Arithmetic.** On `Nat` and `Int`, sums of products of literals and atoms are put in a normal form: like terms collected, literals added, atoms in a fixed order. So `x + 1 + 1` becomes `x + 2`, and on `Int`, `2*a + b - a` becomes `a + b`. A comparison of two such sums cancels their common terms: `x + 2 == y + 2` becomes `x == y`. On `Nat`, a subtraction is an atom. The proofs use `omega`'s reflected `Linear` forms, and `omega` itself for comparisons. Permutation rules, as `AddComm`, do not apply to such sums, which the normal form orders.
- **Conditional rules.** A rule with hypotheses applies when they follow from hypotheses in scope or from `simp`, to a depth of 2. So the prelude's `IfPos`, `IfNeg`, `DitePos`, and `DiteNeg` take the branch of an `if` whose condition, or its negation, is a hypothesis: `simp h`.
- **Matching** is up to reducible definitions and instances, but a constructor of a structure in a rule matches only terms built by it: `Set{p}.Has(x)` does not match `s.Has(x)` by eta.
- **Permutations.** A rule that only permutes its parameters, as `AddComm`, applies only when it makes the term smaller in a fixed order, so it cannot loop.
- **Computation.** Closed arithmetic on `Nat` literals is computed, and closed decidable propositions are decided.
- **Constructors.** An equation between different constructors, as `Cons(x, s) == Nil` or `n + 1 == 0`, becomes `False`. One between the same constructor, as `Cons(x, s) == Cons(y, t)`, becomes the equations of its fields that are not proofs, `x == y && s == t`, unless the type of such a field depends on an earlier field. Proofs may depend on earlier fields. Both are proved by `T.NoConfusion` (§8.4).
- **Fails if** nothing changes, or after 5000 rewrites. With `-v` (§6.1), its notes show the rewrites made, each with its rule.

```go
func double(n Nat) Nat { n + n }

theorem Sp(n Nat) n + 0 + 0 == n { simp }

theorem SpOnly(n Nat) double(n) == n + n { simp only double }

theorem SpAt(n Nat, h n + 0 == 5) n == 5 {
	simp at h
	exact h
}

theorem SpStar(a, b Nat, h1 a == b, h2 b == 3) a + 1 == 4 { simp * }

theorem SpLinear(x, y Nat, h x == y) x + 1 + 1 == 2 + y {
	simp // x == y
	exact h
}
```

**`decide`**

- **Effect.** Closes a decidable proposition by evaluating its `Decidable` instance with the kernel. The proof is `OfDecideEqTrue(inst, Eq.Refl(true))`. A proposition with no instance, or with one that does not compute, as `std/classical`'s, is unfolded to its weak head normal form, which may have one: `evens().Has(4)` unfolds to `4 % 2 == 0`. Instance resolution unfolds a `Decidable` goal the same way.
- **Fails if** it evaluates to false, or does not reduce, as when it contains free variables.

```go
theorem Dc() 10 < 20 && 3 != 4 { decide }
```

**`omega`**

- **Effect.** Closes goals of linear arithmetic over `Nat` and `Int`.
- **Facts.** The hypotheses and the negation of the target, made of `+`, `-`, `*` by literals, `/` and `%` by literals, `<`, `<=`, `==`, `!=`, and `&&`, `||`, `!`, `->`. A closed subterm that is not a literal, as `List.Nil.Length()`, is reduced first, within a bound. Other subterms are atoms.
- **Method.** Natural numbers become non-negative integers, with truncated subtraction split into cases, and `x / k` and `x % k` become atoms with their bounds. Disjunctions are split into cases. Each case is decided by the Omega test: equalities are solved exactly over the integers, divided by the gcd of their coefficients, so that `2*a + 2 == 2*b + 1` is refuted; inequalities are eliminated by Fourier–Motzkin with tightening, and an elimination that is not exact splits into the dark shadow and the grey shadows. So `omega` is complete: it fails only if the facts, with their atoms as variables, have an integer solution, or if the search exceeds 50,000 facts.
- **Proof.** The facts are reflected into the prelude's `Term`s, and the certificate, with its steps for equalities and shadows, is checked by `CheckSound`, which the kernel computes.
- **Fails if** the facts have a solution. The message lists the facts; with `-v` (§6.1), its notes show the case splits and the facts of each.

![How omega proves a goal by reflection.](figures/omega.svg)

```go
theorem Om(x, y Int, h x < y) x + 1 <= y { omega }

theorem Om2(n Nat, h n % 2 == 1) n != 0 { omega }
```

<!-- fragment -->
```go
theorem Om3(a, b Int, h 2*a + 2 == 2*b + 1) False { omega }
```

**`ring`**

- **Effect.** Closes an equation `a == b` in a commutative semiring or ring: a type with an instance of the prelude's `CommSemiring` or `CommRing` (§6.13), as `Nat`, `Int`, and `Rat`.
- **Method.** Both sides are reflected into the prelude's `RingExpr`s over atoms, built of `+`, `*`, numerals, `^` by a literal, and, in a ring, `-` and negation. Other subterms are atoms; on `Nat`, so is a subtraction. `Norm` gives a normal form, a sum of monomials in a fixed order with natural coefficients, and `RingCheck`, which the kernel computes, compares those of the two sides; `RingCheckSound` makes the result a proof. In a ring, each side is a difference `p - n` of two such forms, and `a == b` is checked as `p(a) + n(b) == p(b) + n(a)` (`RingCheckR`, `RingCheckRSound`).
- **Fails if** the normal forms differ. The message shows both, as polynomials over the atoms.

```go
theorem Rg(a, b Int) (a + b)*(a+b) == a*a + 2*a*b + b*b { ring }

theorem Rg2(a, b Int) (a - b)*(a+b) == a^2 - b^2 { ring }
```

**`linarith`**: `linarith`, `linarith h1, h2`

- **Effect.** Closes goals of linear arithmetic over an ordered field: a type with an instance of `LinearOrderedField`, as `Rat`.
- **Facts.** The hypotheses, the listed terms, which are proofs, and the negation of the target, if it is a comparison: `<`, `<=`, `==`, and the negations of `<` and `<=`, between sums of products by numerals. A quotient `e / k` by a positive numeral is a new atom `y` with the fact `k * y == e`. Other subterms are atoms. A target `a == b` is proved from the refutations of `a < b` and `b < a`.
- **Method.** Fourier–Motzkin elimination over the field, without tightening. Over a field it is complete: it fails only if the facts, with their atoms as variables, have a solution.
- **Proof.** The elimination gives non-negative multiples of the facts whose sum is a constant that contradicts them. The prelude's lemmas (`linarith.gp`) prove the sum non-negative or positive, `ring` proves it equal to the constant, and a lemma refutes the constant. `LeOrLt`, a law of `LinearOrderedField`, turns the refutation of a negated target into the target, with no axiom.
- **Fails if** the facts have a solution. The message lists them.

```go
import "std/rat"

theorem La(x, y rat.Rat, h1 x < y, h2 2 * y <= 3) x < 3 / 2 { linarith }
```

**`auto`**: `auto`, `auto f, g`, `auto(depth: 8)`

- **Effect.** A depth-first search with backtracking, to a depth of 5. Its steps are `assumption`, `rfl`, `contradiction`, `assumption` up to the symmetry of `==` and `!=` (by `Eq.Symm` and the prelude's `NeSymm`), `intro`, `decide` on closed targets, `omega`, `constructor` on `&&`, `<->`, and `True`, `left` and `right`, destructuring `&&` and `exists` hypotheses, and applying hypotheses, the listed lemmas, and the hints (§6.10). Last, it tries `simp`, if it closes the goal. A step that leaves goals must close them within the depth.
- **Options** are written as keyed arguments, before the lemmas. `depth: n` sets the depth, from 1 to 20. A parenthesis right after `auto` starts its options if a name and `:` follow it. An unknown option is an error.
- **Repetition.** A goal that failed at a depth is not searched again at that depth or a smaller one, in the same call; goals are compared up to the names of their locals.
- **Fails**, with the state unchanged, if it finds no proof. With `-v` (§6.1), its notes show the steps tried at each depth.

```go
theorem Au(a, b, c Prop, f a -> b, g b -> c) a -> c { auto }
```

```go
@auto
theorem Step(n Nat) n < n + 1 { omega }

theorem Au2(a, b, c, d, e, f, g Prop, h1 a -> b, h2 b -> c, h3 c -> d, h4 d -> e, h5 e -> f, h6 f -> g, ha a) g {
	auto(depth: 8)
}
```

**`saturate`**: `saturate`, `saturate f, g`, `saturate(depth: 4)`

- **Effect.** Forward reasoning, as System E's diagrammatic inferences: the facts grow to a fixpoint by the rules, and the target is proved from them.
- **Facts.** The hypotheses, and their parts: conjunctions are taken apart after unfolding, and an equation or inequation `a == b`, `a != b` also gives `b == a`, `b != a`.
- **Rules.** The theorems and axioms marked `@forward` in the package and the packages it imports, directly or not; the lemmas listed after `saturate`; and the hypotheses that are implications or `forall`s. A rule `forall xs, P1 -> … -> Pn -> C` fires for each way its premises match facts, and adds `C`, or its parts.
- **Premises.** A premise is matched against the facts. A premise `a == b` may also hold by `rfl`, a comparison by `linarith` over the facts, and `a != b` by refuting `a == b`: with it as a fact, two rounds of the rules and `linarith` find a contradiction. A parameter that no premise determines ranges over the locals of its type.
- **Rounds.** The rules fire in rounds, until no new fact appears.
- **The target.** A fact proves it, or it is taken apart: `&&` part by part, `!P` and `P -> Q` with `P` as a new fact, `||` by one side, `False` by a fact `P` with `!P`, or `linarith` over the facts. A comparison is proved by `linarith`. Else, for a disjunction among the facts, each case is saturated again and must prove the target: case splits nest to the depth, 3 by default, from 0 to 8. An existential target is not proved: give the witness with `exists`.
- **Bounds.** At most 2000 facts, 16 rounds, and 200000 unifications.
- **Proof.** Each fact carries its proof, so the result is a term; case splits are `Or.Rec`, new facts function literals.
- **Fails**, with the facts derived as notes, if the target is not proved; with `-v` (§6.1), the notes count the facts each rule gave. A rule whose conclusion is `exists` is a construction, which `saturate` cannot apply: `@forward` on it is an error.

```go
axiom Pt() Type

axiom (p Pt) Red(q Pt) Prop

axiom (p Pt) Blue() Prop

@forward
axiom RedBlue(p, q Pt, h p.Red(q)) q.Blue()

@forward
axiom Order(p, q Pt, h p != q) p.Red(q) || q.Red(p)

theorem Some(a, b Pt, h a != b) a.Blue() || b.Blue() { saturate }
```

**The library of automation** is in the prelude, since every package must be able to check the proofs tactics build: `OfDecideEqTrue`, the congruence lemmas of `simp` and `Funext`, the classes of `ring` and `linarith`, and the reflected arithmetic of `omega`, `ring`, and `linarith`, with the laws of `Nat` and `Int` they need.

### 7.9 Grammar summary

```
TacticBlock   = "{" TacticSeq "}" .
TacticSeq     = [ Tactic { ";" Tactic } [ ";" ] ] .
Tactic        = LocalDecl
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
              | "clear" IdentifierList
              | "rename" identifier "as" identifier
              | "specialize" Expr
              | "generalize" Expr "==" identifier [ "as" identifier ]
              | "subst" identifier
              | "injection" identifier [ "as" IdentifierList ]
              | "funext" [ IdentifierList ]
              | "trace"
              | "sorry"
              | CasesTactic | IfTactic | InductionTactic | CalcTactic
              | FocusTactic | TryTactic | ForTactic | AllTactic
              | SimpTactic | "decide" | "omega" | "ring" | "linarith" [ ExprList ]
              | AutoTactic | SaturateTactic .
RewriteRule   = [ "<-" ] Expr .
Location      = "at" ( "*" | LocationItem { "," LocationItem } ) .
LocationItem  = identifier | "|-" .
QualifiedName = identifier { "." identifier } .
SimpTactic    = ( "simp" | "simp?" ) [ "only" ] [ SimpArg { "," SimpArg } ] [ Location ] .
SimpArg       = "*" | Expr .
AutoTactic    = "auto" [ "(" AutoOption { "," AutoOption } [ "," ] ")" ] [ ExprList ] .
SaturateTactic = "saturate" [ "(" AutoOption { "," AutoOption } [ "," ] ")" ] [ ExprList ] .
AutoOption    = identifier ":" Expr .
```

Tactic names other than the keywords `exists`, `for`, `if`, and `sorry` are identifiers recognized by position. The scrutinee of `cases` and the condition of `if` are header contexts (§5.12).

## 8. Semantics

The *elaborator* translates source into a small core language, which the *kernel* checks. Only the kernel is trusted. Instance resolution, termination checking, `switch` compilation, and tactics all run in the elaborator, and are trusted only through their output passing the kernel. This chapter defines the core, its typing rules, and the translation.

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

Bound variables are de Bruijn indices. Binder names, and whether a binder is implicit or instance-implicit, are kept for the elaborator and for display; the kernel ignores them.

### 8.2 Environment

The kernel checks a sequence of declarations, each with a qualified name (§8.9) and a list of level parameters:

| Declaration | Content | Unfolds |
|:---|:---|:---|
| definition | type and value | yes (δ) |
| theorem | statement and proof | only to compute (§8.3) |
| axiom | type | never |
| inductive group | types, constructors, generated eliminators | by ι-reduction (§8.4) |
| quotient primitives | `Quot`, `Quot.Mk`, `Quot.Lift`, `Quot.Ind` | `Quot.Lift` by ι-reduction |

A declaration uses only declarations already in the environment. Recursive groups arrive compiled to non-recursive terms (§8.6), so the kernel never sees recursion.

**Built-in declarations.**

- **Natural numbers.** The kernel declares `Bool`, `Nat`, and the functions on `Nat` it computes on literals: `Pred`, `Add`, `Sub`, `Mul`, `Pow`, `Div`, `Mod`, `Beq`, `Ble`. Each is an ordinary definition by `Nat.Rec`, checked as any other, so literal arithmetic agrees with it.
- **Strings.** Before it accepts string literals, the kernel checks that the prelude's `List`, `Char`, `Char.OfNat`, `String`, and `String.Mk` have the expected types.
- **Quotients.** The kernel declares the quotient primitives and `Quot.Sound`, after checking that `Eq` and `Eq.Refl` have the prelude's types.

Each of the three is one step of the sequence of declarations, at its place in the prelude: the natural numbers first, strings after the prelude's `List`, `Char`, and `String`, and quotients after `Eq`. So the sequence, which `goproof export` writes, rebuilds the whole environment.

### 8.3 Typing rules

The rules are those of the Calculus of Inductive Constructions with non-cumulative universes, as in Lean 4:

- **Universes.** `Sort(ℓ)` has type `Sort(ℓ+1)`. There is no `Type : Type`, and universes are not cumulative: `Nat : Type` does not give `Nat : Type(1)`. `ULift` moves a type up.
- **Function types.** If `A : Sort(u)` and `B : Sort(v)`, then `Π(x : A). B : Sort(imax(u, v))`, where `imax(u, v)` is `0` if `v` is `0`, and `max(u, v)` otherwise. So a `forall` with a propositional body is a proposition, whatever it quantifies over: `Prop` is *impredicative*.
- **Abstraction, application, `let`.** As usual. Application substitutes the argument into the result type, and a `let` body sees the value.
- **Conversion.** If `e : A` and `A` is definitionally equal to `B`, then `e : B`.

**Definitional equality** is the least congruence closed under:

| Rule | Meaning |
|:---|:---|
| β | `(λ(x : A). b) a` ≡ `b[a/x]` |
| δ | a constant ≡ its definition, with its level arguments |
| ζ | `let x := v; b` ≡ `b[v/x]` |
| ι | an eliminator applied to a constructor ≡ the matching case (§8.4) |
| η | `λ(x : A). f x` ≡ `f` |
| structure η | `x` ≡ `Mk(x.1, …, x.n)`, for `x` of a structure type |
| proof irrelevance | `p` ≡ `q` whenever `p, q : P` and `P : Prop` |
| literals | `n` ≡ `Succ(…Succ(Zero))`. The kernel computes `+ - * / % ^ == <=` on literals, with arbitrary precision; `^` only for exponents up to 2²⁴. A string literal ≡ `String.Mk` of the list of its characters, one per code point. |

Levels are compared up to the laws of `max` and `imax`.

**Theorems in ι-reduction.** Theorems unfold in one place only: a proof being eliminated is unfolded until it is a constructor. This makes well-founded recursion compute (§6.9): it eliminates `Acc`, which reduces only on `Acc.Intro`, while well-foundedness is proved by theorems. Unfolding is sound by proof irrelevance. A proof that uses an axiom stays stuck, so a function by well-founded recursion computes only if its well-foundedness proof uses no axioms. Lean 4's kernel unfolds theorems everywhere.

**Bounded memory.** The kernel's caches are cleared when full, so long reductions run in bounded memory. Reduction itself is not bounded in time.

### 8.4 Inductive types

An inductive group (§6.7.2) is accepted if:

1. **Types.** Each type has the form `Π(params). Π(indices). Sort(ℓ)`, all with the same parameters.
2. **Constructors.** Each constructor has the form `Π(params). Π(fields). T(params, idx…)`, with the type's parameters unchanged, and `T` a type of the group.
3. **Strict positivity.** In each field type, the group's types do not occur, or the field type is `Π(y : B…). T'(params, idx…)` where the `B`s and `idx…` do not mention them. `Node(children Forest[A])` and `Lim(f func(Nat) Ord)` are allowed; `Bad(f func(Bad) Nat)` is not.
4. **Universe.** For a type not in `Prop`, each field's universe is at most the type's.

For each type `T`, the kernel generates the eliminator `T.Rec`. It takes a *motive* `C : Π(indices). Π(t : T(params, indices)). Sort(w)`, one *minor premise* per constructor, which receives the fields and an induction hypothesis per recursive field, and the *major premise*, the value eliminated. `T.Rec` applied to a constructor reduces to that constructor's minor premise, applied to the fields and the recursive results.

**Elimination from `Prop`.** A type in `Prop` eliminates only into `Prop` (`w = 0`), unless it has at most one constructor, all of whose fields are proofs or occur in the constructor's result indices. `False`, `And`, and `Eq` eliminate into any universe; `Or` and `Exists` do not. So a proof of `exists(n Nat) P(n)` cannot be taken apart to compute a number.

**K-like reduction.** For a type in `Prop` with one constructor without fields, as `Eq`, `T.Rec` reduces on *any* proof of the right type, not only on the constructor: a proof of `a == a` acts as `Eq.Refl`. It is decided by the major premise's type, without reducing the proof.

**Derived constants.** The elaborator derives these from `T.Rec`, as Lean 4 does. They are definitions, checked by the kernel:

- **`T.CasesOn`**: `T.Rec` without induction hypotheses. `switch`, destructuring, and `cases` compile to it.
- **`T.Below(t)`**: the results of recursion on the values structurally smaller than `t`, nested in `PProd`s ending with `PUnit`.
- **`T.BRecOn(t, F)`**: course-of-values recursion, where `F` computes the result from those in the `Below`. Structural recursion compiles to it.
- **`T.NoConfusionType(P, v1, v2)`**: for one constructor, `(equal fields → P) → P`; for different ones, `P`. Dependent fields compare by `HEq`, and proofs are not compared.
- **`T.NoConfusion(h)`**: from `h` proving `v1 == v2`, a proof of `T.NoConfusionType(P, v1, v2)`. So constructors are injective and disjoint.

For a mutual group, `Below` and `BRecOn` take a motive, and `BRecOn` a function, for each type. Types that eliminate only into `Prop` get only `CasesOn`.

**Structures** have the constructor `T.Mk`. A field `x.f` is the primitive projection `x.i`, with structure η.

**Quotients.** As in Lean 4, `Quot[A](r)`, `Quot.Mk`, `Quot.Lift`, and `Quot.Ind` are built in, and `Quot.Lift(f, h)(Quot.Mk(r, a))` reduces to `f(a)`. The equation of related elements is the axiom `Quot.Sound` (§8.7).

### 8.5 From surface to core

| Surface | Core |
|:---|:---|
| `Prop`, `Type(n)`, `Sort(u)` | `Sort(0)`, `Sort(n+1)`, `Sort(u)` |
| `func(x A) B`, `forall(x A) B`, `A -> B` | `Π(x : A). B` |
| `[x A]` | `Π`, marked implicit or instance-implicit for the elaborator |
| `func(x A) { e }` | `λ(x : A). e` |
| `f(a, b)` | `f a b`, with implicit and instance arguments inserted |
| `T(e)` | `e`, or `Coe.coe(e)` with an instance of `Coe[S, T]` |
| `x := e` | `let x := e; …` |
| `x.f`, field | projection `x.i` |
| `x.f(…)`, method | `T.f x …` |
| `T{…}`, `{…}` | `T.Mk …` |
| `a == b` | `Eq a b` |
| `A && B`, `A \|\| B`, `!A`, `A <-> B` | `And A B`, `Or A B`, `Not A` (`A → False`), `Iff A B` |
| `exists(x A) P` | `Exists (λ(x : A). P)` |
| operators | class members (§5.7); on `Nat`, the kernel's functions |
| `42` at `T` | `42` if `T` is `Nat`, else `OfNat.ofNat T 42 inst` |
| `if c { a } else { b }` | `Ite c inst a b`, with `inst : Decidable c` |
| `if h := c { a } else { b }` | `Dite c inst (λ(h : c). a) (λ(h : ¬c). b)` |
| `decide(p)` | `decide p inst` |
| `switch`, destructuring, `cases` | `T.CasesOn` |
| structural recursion | `T.BRecOn` |
| `decreasing` recursion | `WellFounded.Fix` on the parameters packed in `PSigma`s |
| mutual recursion | the group's `BRecOn`, results tupled in `PProd`s; or `WellFounded.Fix` on a `PSum` |
| `func`, `theorem`, `axiom` | definition, theorem, axiom |
| `type T = E` | definition, unfolded eagerly by the elaborator |
| `inductive`, `struct` | inductive group |
| `interface`, `instance` | structure and definition, marked for resolution |
| `var` | extra leading `Π` parameters of each declaration that includes it |
| `proof { … }` | the term the tactics build |
| `sorry` | the axiom `SorryAx T` |

Implicitness, instances, coercions, operators, methods, and `var` are resolved by the elaborator. The kernel sees explicit terms only.

### 8.6 Termination

The kernel has no termination checker. The elaborator compiles every recursive definition to a non-recursive term, through eliminators or `WellFounded.Fix`, and the proof obligations of well-founded recursion become arguments the kernel checks. A non-terminating definition cannot be expressed so; a bug in the termination checker can reject a definition, but not make the logic inconsistent.

**Compilation.** A body is elaborated with the recursive calls as calls of a local. Then each call is replaced: by a projection from the `Below` of a smaller value (structural), or by the induction hypothesis applied to the arguments and a proof of the obligation (well-founded). Each `T.CasesOn` in the body generalizes the `Below` or the hypothesis, as a `switch` generalizes locals (§5.11), so at each call it is about the refined parameters.

**Computation.** Both forms compute: `#eval` of a well-founded definition unfolds the prelude's proofs of well-foundedness, which use no axioms.

**Equation theorems.** After a recursive group is added, the elaborator states each function's equations as theorems in its namespace, for `unfold` and `simp`:

- **Leaf equations.** The case tree of the body gives one equation per leaf, `f.Eq1`, `f.Eq2`, … in leaf order. The left side is `f` applied to the leaf's patterns, with numbers as numerals and `n + k`; the right side is the leaf's value. Leaves do not overlap, so equations have no hypotheses. Pattern variables are implicit parameters. A `default` case that the tree splits gives several equations. A `switch` on a term that is not a variable, as `switch p(x)`, is not split: it stays in the right side of its leaf's equation. A function with more than 64 leaves has none.
- **Unfolding.** `f.Unfold` states `f(xs) == body` for all parameters.
- **Proofs.** Structural equations hold by `Eq.Refl`; well-founded ones by `WellFounded.FixEq`. `f.Unfold` is proved by the body's case split.
- **Limits.** A split that solves index equations gives equations for the constructors whose indices match. There are none when a split's indices neither match nor conflict, and none for theorems or non-recursive functions, which `unfold` unfolds by δ.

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

### 8.7 Axioms

The kernel trusts these, and nothing else.

**Quotient soundness**, built into the kernel with the quotients. In Goproof notation, though its qualified name cannot be declared in source:

<!-- fragment -->
```go
axiom Quot.Sound[u Level, A Sort(u), r func(A, A) Prop, a, b A](h r(a, b)) Quot.Mk(r, a) == Quot.Mk(r, b)
```

**The axioms of the standard library**, declared in source:

<!-- fragment -->
```go
axiom Propext[a, b Prop](h a <-> b) a == b              // std/logic
axiom Choice[u Level, A Sort(u)](h Nonempty[A]) A       // std/classical
```

- **`Propext`** makes equivalent propositions equal. `rewrite` with an equivalence uses it.
- **`Choice`** turns non-emptiness into an element. Excluded middle (`Em`) follows from `Choice`, `Propext`, and `Quot.Sound` by Diaconescu's argument, so it is a theorem of `std/classical`.
- **Function extensionality** (`Funext`, predeclared) follows from `Quot.Sound`. `simp` uses it to rewrite in the body of a function literal (§7.8), so only such proofs depend on the axiom.

These axioms are consistent together, as in Lean 4, and any declaration may use them. `#axioms` reports which ones a declaration uses. Reduction stops at axioms, so a term built with `Choice` does not compute.

**User axioms and `sorry`.** A user `axiom` is a new assumption, reported by `#axioms`, and the user's responsibility. `sorry` is the axiom `SorryAx(T)`, always reported with a warning. A theorem that depends on `SorryAx` is not proved.

### 8.8 What the kernel trusts

The trusted base of a proof is:

1. the kernel;
2. the axioms of §8.7, and any user axioms `#axioms` reports;
3. the statements of the theorems relied on, as read by a person.

The parser, elaborator, instance resolution, termination checking, tactics, automation, and cache are not trusted. A bug in any of them can only reject a correct proof, or build a term the kernel rejects.

**Checking again.** The kernel's declarations, in order, are a complete certificate of a package and its imports: the elaborator's other calls to the kernel only ask questions, and need no trust. `goproof export` writes them, and `gpverify`, which contains only the kernel and a reader of the format, checks them again (§6.1). Its acceptance relies on the kernel, the reader, and the axioms it lists. The export carries its own definitions, so a statement means what they say: `gpverify -show` prints it, and `-expect` compares it with that of a reference.

### 8.9 Names in the core

Every declaration has a qualified kernel name: the import path of its package, its namespace path (a type for constructors, eliminators, and methods; a function for equations), and its name:

```
"std/prelude".Nat                 a type
"std/prelude".Nat.Succ            a constructor
"std/prelude".Nat.Rec             its eliminator
"std/classical".Em                a theorem
"example.com/m".Nat.Double        a method on Nat declared in another package
"example.com/m".add.Eq2           an equation of a recursive function
```

Methods of one type declared in different packages never clash in the kernel; only selectors can be ambiguous (§6.5). Name resolution, order, and visibility are enforced by the elaborator; the kernel ignores visibility.

## 9. The standard library

The standard library is written in Goproof, and carried by the checker. Every package sees the prelude (§6.13). The other packages are imported:

| Package | Contents | Axioms |
|:---|:---|:---|
| `std/eq` | substitution (`Subst`), congruence (`CongrFun`, `Congr`, `CongrArg2`), `!=` lemmas, casts along type equations, and `HEq` | none |
| `std/logic` | the axiom `Propext`, and the laws of the connectives, `True`, `False`, and `exists` | `Propext`, `Quot.Sound` |
| `std/classical` | the axiom `Choice`, indefinite description (`Choose`, `ChooseSpec`), `Skolem`, excluded middle `Em`, `ByContradiction`, `NotNot`, and `PropDecidable`, an instance of `Decidable` for every proposition, of priority 0, so that `if` takes any condition (import it with `_` for the instance alone) | all three |
| `std/list` | the methods `Length`, `Append`, `Map`, `Foldr`, `Foldl`, `Reverse`, `Filter`, `Get`, `At` (by a `Fin`), `Take`, `Drop`, `Zip`, `All`, `Any`; membership `Mem(a, xs)`, decidable, and `Sorted(r, xs)`, by recursion; permutations `Perm(xs, ys)`, an inductive predicate; and their laws, as `AppendAssoc`, `MemAppend`, and `PermReverse` | none |
| `std/option` | `Option[A]` (`None`, `Some`), `Map`, `Bind`, `GetD`, `IsSome`, `IsNone`, `Get`, their laws, and decidable equality | none |
| `std/sum` | `Sum[A, B]` (`Inl`, `Inr`), `Elim`, `Swap`, `Map`, `IsLeft`, their laws, and decidable equality | none |
| `std/subtype` | `Subtype[A, p]` (fields `Val`, `Property`), and its extensionality | none |
| `std/fin` | `Fin[n]`, the numbers below `n` (fields `Val`, `IsLt`), numerals modulo `n` in `Fin[n+1]`, `Last`, `Succ`, `CastSucc`, extensionality, and decidable equality | none |
| `std/bool` | the laws of `not`, `and`, `or`, and `decide` | none |
| `std/prod` | `Swap` and `Map` on pairs, the laws of `fst` and `snd`, and the extensionality of `Prod` and `Sigma` | none |
| `std/strings` | `ToNat` on characters; `Length`, `Append`, and `OfList` on strings, through their `List[Char]`; their laws, and extensionality | none |
| `std/order` | the classes `Preorder`, `PartialOrder`, and `LinearOrder` over `LE` and `LT`, `Min` and `Max`, their laws, `Trans` instances for `calc`, and instances for `Nat`, `Int`, and `Bool` | none |
| `std/nat` | divisibility `Dvd(a, b)`, decidable; `Gcd` and `Lcm`, `GcdMulLeft`, Euclid's lemma (`CoprimeDvd`), and `GcdDivGcd`; `NatAbs` on integers, and `IntGcd(a, b)`, the `Gcd` of their absolute values; `Prime`, decidable, `Factorial`, and the infinitude of primes (`ExistsPrimeGe`); decidable bounded quantifiers (`DecForallLt`); the laws of `^` (`PowAdd`, `PowMul`) | none |
| `std/set` | `Set[A]`, a structure holding a predicate `Pred`, with membership `s.Has(x)`, `Subset`, `Union`, `Inter`, `Diff`, `Compl`, `Empty`, `Univ`, their laws, and extensionality | `Propext`, `Quot.Sound` |
| `std/algebra` | the classes `Semigroup`, `Monoid`, `CommMonoid`, `Group`, `CommGroup`, `Semiring`, and `Ring`, generic lemmas (`UnitUnique`, `NpowAdd`, `PlusZero`), instances for `Nat` and `Int`, and of `Semiring` and `Ring` for every `CommSemiring` and `CommRing` of the prelude, so that its lemmas apply to them | none |
| `std/rat` | `Rat`, the rationals, as reduced fractions (fields `Num`, an `Int`, and `Den`, a `Nat`, with proofs that `Den` is positive and coprime with `Num`), so that equality is structural and decidable; `Frac(n, d)`, the fraction `n/d` of integers, and `MkRat(n, d, h)`, of a positive denominator; numerals, and coercions from `Nat` and `Int` (`OfInt`); `+`, `-`, `*`, `/` (with `x / 0 == 0`), `Inv`, `Abs`, `Floor`, `Ceil`, and the order by cross products, decidable; their laws (`Ext`, `MkRatEq`, `FloorLe`), and instances of `CommRing`, `Field`, and `LinearOrderedField` | none |

**The prelude** (`std/prelude`) holds:

- **Data** (`data.gp`, `classes.gp`): the predeclared types, the classes of operators, and their instances.
- **Logic** (`logic.gp`, `decidable.gp`): equality, the connectives, `Decidable` and its instances, `Ite`, `Dite`, `decide`, and `OfDecideEqTrue`.
- **Natural numbers** (`nat_add.gp`, `nat_mul.gp`, `nat_sub.gp`, `nat_order.gp`, `nat_div.gp`): the laws of `+`, `*`, `-`, `/`, `%`, and the order, as methods: `n.AddComm(m)`, `Nat.LtTrans`, `Nat.ModLt`.
- **Integers** (`int_rep.gp`, `int_ring.gp`, `int_order.gp`, `int_nat.gp`, `int_cast.gp`): the laws of a commutative ring and of the order on `Int`, and of the coercion from `Nat`.
- **Recursion** (`wf.gp`): `Acc`, `WellFounded`, `InvImage`, `Lex`, and the well-foundedness of `<` on `Nat`.
- **Algebra** (`algebra.gp`): the classes `CommSemiring`, `CommRing`, `Field`, and `LinearOrderedField`, with instances for `Nat` and `Int`, and `Int.Pow`.
- **Automation** (`simp.gp`, `omega.gp`, `ring.gp`, `linarith.gp`): the congruence lemmas of `simp`, `Funext`, and the reflected arithmetic of `omega`, `ring`, and `linarith`. `funext.gp`, `algebra.gp`, `ring.gp`, and `linarith.gp` are checked after the rest of the prelude, which they use, `Quot.Sound` included.

Lemmas about a type are methods on it (§6.5). The prelude uses no axioms but `Quot.Sound`, in `Funext`. Divisibility has no operator, since `|` is bitwise or (§5.7): it is written `nat.Dvd(a, b)`. A set-builder is a literal of a function literal: `set.Set[Nat]{func(n Nat) { n > 2 }}`. [std/README.md](../std/README.md) is the guide to the library: what goes where, naming, and `@simp`.

## Appendix A. Grammar

The complete syntax, collected from the chapters above. Lexical tokens are defined in §4.

```
SourceFile     = PackageClause ";" { ImportDecl ";" } { TopLevelDecl ";" } .
PackageClause  = "package" identifier .
ImportDecl     = "import" ( ImportSpec | "(" { ImportSpec ";" } ")" ) .
ImportSpec     = [ identifier | "." ] ImportPath .
ImportPath     = string_lit .
TopLevelDecl   = { Attribute [ ";" ] } Declaration | Directive .
Attribute      = attribute [ Arguments ] .
Directive      = directive Expr .
Declaration    = VarDecl | FuncDecl | TheoremDecl | AxiomDecl | TypeDecl | InstanceDecl .

VarDecl        = "var" ( VarSpec | "(" { VarSpec ";" } ")" ) .
VarSpec        = IdentifierList Expr | TypeParams .
FuncDecl       = "func" [ Receiver ] identifier Signature Expr [ Decreasing ] Block .
TheoremDecl    = "theorem" [ Receiver ] identifier Signature Expr [ Decreasing ] TacticBlock .
AxiomDecl      = "axiom" [ Receiver ] identifier Signature Expr .
Receiver       = "(" identifier Expr ")" .
Decreasing     = "decreasing" Expr [ ProofExpr ] .
TypeDecl       = "type" identifier [ TypeParams ] TypeSpec .
TypeSpec       = "=" Expr | InductiveType | StructType | InterfaceType .
InductiveType  = "inductive" [ Parameters ] [ Expr ] "{" { CtorDecl ";" } "}" .
CtorDecl       = identifier [ TypeParams ] [ Parameters ] [ ":" Expr ] .
StructType     = "struct" [ Expr ] "{" { FieldDecl ";" } "}" .
FieldDecl      = IdentifierList Expr | EmbeddedField .
EmbeddedField  = PatternName [ TypeArgs ] { TypeArgs | "." identifier } .
InterfaceType  = "interface" [ Expr ] "{" { MemberDecl ";" } "}" .
MemberDecl     = identifier Signature Expr | IdentifierList Expr | EmbeddedField .
InstanceDecl   = "instance" identifier [ TypeParams ] Expr LiteralValue .

Signature      = [ TypeParams ] Parameters .
TypeParams     = "[" TypeParamDecl { "," TypeParamDecl } [ "," ] "]" .
TypeParamDecl  = IdentifierList ( Expr | "Level" ) .
Parameters     = "(" [ ParamList [ "," ] ] ")" .
ParamList      = ParamDecl { "," ParamDecl } .
ParamDecl      = [ IdentifierList ] Expr .
IdentifierList = identifier { "," identifier } .

Expr           = UnaryExpr | Expr binary_op Expr | FuncType | QuantExpr .
UnaryExpr      = PowerExpr | unary_op UnaryExpr .
PowerExpr      = PrimaryExpr [ "^" UnaryExpr ] .
PrimaryExpr    = Operand
               | PrimaryExpr Selector
               | PrimaryExpr TypeArgs
               | PrimaryExpr Arguments
               | TypeName LiteralValue .
TypeName       = identifier { "." identifier } [ TypeArgs ] .
Operand        = Literal | identifier | "sorry" | Universe
               | "(" Expr ")" | LiteralValue | FuncLit
               | IfExpr | SwitchExpr | ProofExpr .
Selector       = "." identifier .
binary_op      = "||" | "&&" | "->" | "<->" | rel_op | add_op | mul_op .
rel_op         = "==" | "!=" | "<" | "<=" | ">" | ">=" .
add_op         = "+" | "-" | "|" | "~" .
mul_op         = "*" | "/" | "%" | "<<" | ">>" | "&" .
unary_op       = "-" | "!" | "~" .

Universe       = "Prop" | "Type" [ "(" Level ")" ] | "Sort" "(" Level ")" .
Level          = int_lit | identifier | Level "+" int_lit
               | "max" "(" Level "," Level ")" | "imax" "(" Level "," Level ")"
               | "(" Level ")" .
FuncType       = "func" Signature Expr .
QuantExpr      = "forall" Signature Expr | "exists" Parameters Expr .
FuncLit        = "func" Signature [ Expr ] Block .
Arguments      = "(" [ ExprList [ "," ] ] ")" | "(" [ ExprList "," ] "..." [ "," ] ")" .
TypeArgs       = "[" TypeArg { "," TypeArg } [ "," ] "]" .
TypeArg        = [ identifier ":" ] Expr .
ExprList       = Expr { "," Expr } .
Literal        = int_lit | char_lit | string_lit .
LiteralValue   = "{" [ ElementList [ "," ] ] "}" .
ElementList    = Element { "," Element } .
Element        = [ identifier ":" ] Expr .
Block          = "{" BlockBody "}" .
BlockBody      = { LocalDecl ";" } Expr [ ";" ] .
LocalDecl      = IdentifierList [ "," "..." ] ":=" ExprList
               | "var" IdentifierList Expr "=" ExprList .
IfExpr         = "if" [ identifier ":=" ] Expr Block "else" ( IfExpr | Block ) .
SwitchExpr     = "switch" ExprList "{" { CaseClause } "}" .
CaseClause     = ( "case" PatternAlts | "default" ) ":" BlockBody .
PatternAlts    = PatternList { "|" PatternList } .
PatternList    = Pattern { "," Pattern } .
Pattern        = SimplePattern [ "+" int_lit ] .
SimplePattern  = "_" | Literal | PatternName [ PatternArgs ] [ "(" [ PatternList [ "," ] ] ")" ]
               | "{" [ PatternList [ "," ] ] "}" | "(" Pattern ")" .
PatternName    = identifier { "." identifier } .
PatternArgs    = "[" PatternArg { "," PatternArg } [ "," ] "]" .
PatternArg     = [ identifier ":" ] Pattern .
ProofExpr      = "proof" TacticBlock .

TacticBlock    = "{" TacticSeq "}" .
TacticSeq      = [ Tactic { ";" Tactic } [ ";" ] ] .
Tactic         = LocalDecl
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
               | "clear" IdentifierList
               | "rename" identifier "as" identifier
               | "specialize" Expr
               | "generalize" Expr "==" identifier [ "as" identifier ]
               | "subst" identifier
               | "injection" identifier [ "as" IdentifierList ]
               | "funext" [ IdentifierList ]
               | "trace"
               | "sorry"
               | CasesTactic | IfTactic | InductionTactic | CalcTactic
               | FocusTactic | TryTactic | ForTactic | AllTactic
               | SimpTactic | "decide" | "omega" | "ring" | "linarith" [ ExprList ]
               | AutoTactic | SaturateTactic .
RewriteRule    = [ "<-" ] Expr .
Location       = "at" ( "*" | LocationItem { "," LocationItem } ) .
LocationItem   = identifier | "|-" .
QualifiedName  = identifier { "." identifier } .
CasesTactic    = "cases" Expr [ CaseBlock ] .
IfTactic       = "if" [ identifier ":=" ] Expr TacticBlock "else" ( IfTactic | TacticBlock ) .
InductionTactic = "induction" identifier [ "using" Expr ] [ "generalizing" IdentifierList ] [ CaseBlock ] .
CaseBlock      = "{" { TacticCase } "}" .
TacticCase     = ( "case" identifier [ "(" [ IdentifierList ] ")" ] | "default" ) ":" TacticSeq .
CalcTactic     = "calc" "{" { CalcStep ";" } "}" .
CalcStep       = Expr ":" Expr .
FocusTactic    = TacticBlock .
TryTactic      = "try" TacticBlock [ "else" ( TryTactic | TacticBlock ) ] .
ForTactic      = "for" TacticBlock .
AllTactic      = "all" TacticBlock .
SimpTactic     = ( "simp" | "simp?" ) [ "only" ] [ SimpArg { "," SimpArg } ] [ Location ] .
SimpArg        = "*" | Expr .
AutoTactic     = "auto" [ "(" AutoOption { "," AutoOption } [ "," ] ")" ] [ ExprList ] .
SaturateTactic = "saturate" [ "(" AutoOption { "," AutoOption } [ "," ] ")" ] [ ExprList ] .
AutoOption     = identifier ":" Expr .
```

Some rules are not in the EBNF:

- **Bracket arguments** are all positional or all keyed, and a key is not `_` (§5.6). A pattern's bracket argument has a key only after a simple name (§5.11).
- **Brackets** are never empty.
- **Composite literals** build a single-constructor type or a list; the elements of a list literal have no keys (§5.9).
- **`Level`** is only the type of a bracket parameter, before the others (§5.2).
- **Bracket parameters** are named.
- **Comparisons** do not associate (§5.7).
- **Header contexts** do not recognize composite literals and function literals outside parentheses, except composite literals in theorem statements, measures, `if`, `switch`, and `cases` where the braces cannot be the block (§5.12).
- **Nesting** deeper than 1000 levels is an error.

The abstract syntax is in `doc/grammar.asdl`, the checker's AST in `doc/ast.asdl`, and the core language of §8 in `doc/core.asdl`.

## Appendix B. Diagnostics

The checker reports errors, warnings, and notes in the style of GCC, on standard error. The output of directives goes to standard output.

```
proof.gp:13:20: error: rfl: add(0, Nat.Succ(k)) and Nat.Succ(k) are not definitionally equal
   13 | 	case Succ(k, ih): rfl
      | 	                  ^
proof.gp:13:20: note: k Nat
proof.gp:13:20: note: ih add(0, k) == k
proof.gp:13:20: note: |- add(0, Nat.Succ(k)) == Nat.Succ(k)
```

- **Header.** `file:line:column: severity: message`. Lines and columns start at 1; columns count code points. The severity is `error`, `warning`, or `note`.
- **Excerpt.** The source line, with a caret under the column.
- **Notes.** More information at the same position: expected and found types, or the goals at a failing tactic.
- **Goals.** Every error inside a tactic, including one in a term it elaborates, as in `exact e`, shows the goals at that tactic.
- **Mismatches.** Expected and found types are printed so that they differ: with implicit arguments, then universe levels, as needed. When they differ only inside, a note shows the first subterms that differ, after unfolding the definitions at their heads as needed: for `n + n == 5` against `double(n) == 4`, it is `5` against `4`.
- **Unsolved metavariables** name their origin: "cannot infer the implicit argument A of Eq.Refl".
- **Unknown names.** "undefined: x" has a note "did you mean y?" when a name in scope is close to `x`.
- **Order.** Source order, files in name order.
- **Position.** At the smallest construct responsible: a token, an expression, or a tactic; the closing `}` of a tactic block for unsolved goals; the first line of a declaration for problems with all of it; the first declaration of a recursive group for problems with the group; and `sorry` itself.
- **Elaboration errors.** After an error in an expression, the checker goes on with an error term in its place, so independent errors are all reported, but not errors that follow from an earlier one. A declaration with an error is not added, and declarations that use it are skipped silently.
- **Memory and time.** A check that exceeds the memory limit or the time limit (§6.1) stops with one error, and checks no more of its package:

  ```
  big.gp:4:1: error: memory limit exceeded (4GiB)
      4 | #eval ack(4, 2)
        | ^
  ```

- **Recovery.** After a lexical or syntax error, the checker skips to the next line that begins, in its first column, with a declaration keyword, an attribute, or a directive. So each declaration reports at most one such error.
- **Colors.** On a terminal, diagnostics have GCC's colors: the position bold, `error:` bold red, `warning:` bold magenta, `note:` bold cyan, and the caret green. `-color=auto|always|never` overrides this; a non-empty `NO_COLOR` disables colors in `auto` mode.

The examples in `examples/testdata/errors/` show the diagnostics for each kind of error.

## Appendix C. Differences from Go and Lean

**From Go.** Goproof keeps Go's lexical structure, package system, declaration syntax, and formatting. It differs where proofs require:

- Terms and types share one syntax, and functions are curried values (§5).
- Bracket parameters are implicit arguments, and interfaces are type classes with laws, satisfied only by declared instances (§6.7.4, §6.8).
- Every expression has a value: `if` needs `else`, a block ends with its value, and there is no `return`, loop, or assignment.
- `switch` matches patterns; a comma separates scrutinees, not alternatives (§5.11).
- Lists are `List[A]`, with literals `List[A]{a, b}` in place of slices `[]A{a, b}` (§5.9).
- `==` and the logical operators build propositions (§5.7). `^` is exponentiation, and `~` is exclusive or.
- Integer literals are unbounded natural numbers. There are no floating-point numbers.
- Methods may be declared on types of other packages (§6.5), and embedded structures share common ancestors (§6.7.3).
- A struct is comparable with `==` when its fields are, as in Go, by a derived instance of `DecidableEq` (§6.7.3).
- Identifiers may use Greek, Cyrillic, and mathematical letters, with subscripts and primes (§4.4).

**From Lean 4.** The logic and the kernel are Lean's, with these differences:

- The syntax is Go's, with a fixed set of operators and no user notation or macros. List literals are `{a, b}`, not `[a, b]` (§5.9).
- Every variable is declared; there are no auto-bound implicits (§5.3). `var` replaces `variable`.
- There are no implicit coercions: a coercion is inserted only by a conversion `T(e)` (§5.6).
- Declarations may appear in any order; mutual recursion is found from references (§6.2).
- Theorems unfold only to compute, in ι-reduction (§8.3).
- Instances are ordered by priority, specificity, and package dependencies, never by source position (§6.8).
- There is no `noncomputable`: evaluation is kernel reduction, which stops at axioms.
- Tactic combinators are blocks: `{ }`, `try`, `for`, `all` (§7.7).
