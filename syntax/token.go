package syntax

import (
	"maps"
	"slices"
	"strconv"
)

// Token is a lexical token kind (spec §4.2).
type Token int

const (
	ILLEGAL Token = iota
	EOF
	COMMENT

	literalBeg
	IDENT     // x
	INT       // 42
	CHAR      // 'a'
	STRING    // "abc"
	DIRECTIVE // #check
	ATTRIBUTE // @simp
	literalEnd

	operatorBeg
	ADD    // +
	SUB    // -
	MUL    // *
	QUO    // /
	REM    // %
	AND    // &
	OR     // |
	POW    // ^
	TILDE  // ~
	SHL    // <<
	SHR    // >>
	LAND   // &&
	LOR    // ||
	NOT    // !
	EQL    // ==
	NEQ    // !=
	LSS    // <
	LEQ    // <=
	GTR    // >
	GEQ    // >=
	ARROW  // ->
	LARROW // <-
	IFF    // <->
	ASSIGN // =
	DEFINE // :=
	LPAREN // (
	RPAREN // )
	LBRACK // [
	RBRACK // ]
	LBRACE // {
	RBRACE // }
	COMMA  // ,
	SEMI   // ;
	PERIOD // .
	COLON  // :
	ELLIPSIS
	operatorEnd

	keywordBeg
	// Go's keywords (§4.5).
	BREAK
	CASE
	CHAN
	CONST
	CONTINUE
	DEFAULT
	DEFER
	ELSE
	FALLTHROUGH
	FOR
	FUNC
	GO
	GOTO
	IF
	IMPORT
	INTERFACE
	MAP
	PACKAGE
	RANGE
	RETURN
	SELECT
	STRUCT
	SWITCH
	TYPE
	VAR
	// Goproof's keywords.
	AXIOM
	DECREASING
	EXISTS
	FORALL
	INDUCTIVE
	INSTANCE
	PROOF
	SORRY
	THEOREM
	PROP
	SORT
	TYPEU // Type
	LEVEL
	keywordEnd
)

var tokens = [...]string{
	ILLEGAL: "ILLEGAL",
	EOF:     "EOF",
	COMMENT: "COMMENT",

	IDENT:     "IDENT",
	INT:       "INT",
	CHAR:      "CHAR",
	STRING:    "STRING",
	DIRECTIVE: "DIRECTIVE",
	ATTRIBUTE: "ATTRIBUTE",

	ADD:      "+",
	SUB:      "-",
	MUL:      "*",
	QUO:      "/",
	REM:      "%",
	AND:      "&",
	OR:       "|",
	POW:      "^",
	TILDE:    "~",
	SHL:      "<<",
	SHR:      ">>",
	LAND:     "&&",
	LOR:      "||",
	NOT:      "!",
	EQL:      "==",
	NEQ:      "!=",
	LSS:      "<",
	LEQ:      "<=",
	GTR:      ">",
	GEQ:      ">=",
	ARROW:    "->",
	LARROW:   "<-",
	IFF:      "<->",
	ASSIGN:   "=",
	DEFINE:   ":=",
	LPAREN:   "(",
	RPAREN:   ")",
	LBRACK:   "[",
	RBRACK:   "]",
	LBRACE:   "{",
	RBRACE:   "}",
	COMMA:    ",",
	SEMI:     ";",
	PERIOD:   ".",
	COLON:    ":",
	ELLIPSIS: "...",

	BREAK:       "break",
	CASE:        "case",
	CHAN:        "chan",
	CONST:       "const",
	CONTINUE:    "continue",
	DEFAULT:     "default",
	DEFER:       "defer",
	ELSE:        "else",
	FALLTHROUGH: "fallthrough",
	FOR:         "for",
	FUNC:        "func",
	GO:          "go",
	GOTO:        "goto",
	IF:          "if",
	IMPORT:      "import",
	INTERFACE:   "interface",
	MAP:         "map",
	PACKAGE:     "package",
	RANGE:       "range",
	RETURN:      "return",
	SELECT:      "select",
	STRUCT:      "struct",
	SWITCH:      "switch",
	TYPE:        "type",
	VAR:         "var",
	AXIOM:       "axiom",
	DECREASING:  "decreasing",
	EXISTS:      "exists",
	FORALL:      "forall",
	INDUCTIVE:   "inductive",
	INSTANCE:    "instance",
	PROOF:       "proof",
	SORRY:       "sorry",
	THEOREM:     "theorem",
	PROP:        "Prop",
	SORT:        "Sort",
	TYPEU:       "Type",
	LEVEL:       "Level",
}

// String returns the token's canonical ASCII spelling, or its kind name.
func (t Token) String() string {
	if 0 <= t && int(t) < len(tokens) && tokens[t] != "" {
		return tokens[t]
	}
	return "token(" + strconv.Itoa(int(t)) + ")"
}

// IsLiteral reports whether t is an identifier, literal, directive, or
// attribute.
func (t Token) IsLiteral() bool { return literalBeg < t && t < literalEnd }

// IsOperator reports whether t is an operator or punctuation.
func (t Token) IsOperator() bool { return operatorBeg < t && t < operatorEnd }

// IsKeyword reports whether t is a keyword.
func (t Token) IsKeyword() bool { return keywordBeg < t && t < keywordEnd }

var keywords = func() map[string]Token {
	m := make(map[string]Token)
	for t := keywordBeg + 1; t < keywordEnd; t++ {
		m[tokens[t]] = t
	}
	return m
}()

// Keywords returns the keywords, sorted.
func Keywords() []string {
	return slices.Sorted(maps.Keys(keywords))
}

// Lookup returns the keyword token for a word, or IDENT.
func Lookup(word string) Token {
	if t, ok := keywords[word]; ok {
		return t
	}
	return IDENT
}

// aliases are the Unicode spellings of tokens (§4.6).
var aliases = map[rune]Token{
	'→': ARROW,
	'←': LARROW,
	'↔': IFF,
	'∀': FORALL,
	'∃': EXISTS,
	'≠': NEQ,
	'≤': LEQ,
	'≥': GEQ,
	'¬': NOT,
	'∧': LAND,
	'∨': LOR,
}

// Binary operator precedences (§5.7). Unary operators bind at 7.
const (
	LowestPrec = 0
	UnaryPrec  = 7
	PowPrec    = 8
)

// Precedence returns the precedence of a binary operator, or -1.
func (t Token) Precedence() int {
	switch t {
	case IFF:
		return 0
	case ARROW:
		return 1
	case LOR:
		return 2
	case LAND:
		return 3
	case EQL, NEQ, LSS, LEQ, GTR, GEQ:
		return 4
	case ADD, SUB, OR, TILDE:
		return 5
	case MUL, QUO, REM, SHL, SHR, AND:
		return 6
	case POW:
		return 8
	}
	return -1
}
