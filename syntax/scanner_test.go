package syntax

import (
	"fmt"
	"regexp"
	"strings"
	"testing"
)

type scanned struct {
	off int
	tok Token
	lit string
}

// scanAll returns the tokens of src, and its errors as "offset: message".
func scanAll(src string, mode Mode) ([]scanned, []string) {
	fset := NewFileSet()
	f := fset.AddFile("x.gp", []byte(src))
	var errs []string
	var s Scanner
	s.Init(f, func(e *Error) {
		if e.Warning {
			errs = append(errs, fmt.Sprintf("%d: warning: %s", f.Offset(e.Pos), e.Msg))
		} else {
			errs = append(errs, fmt.Sprintf("%d: %s", f.Offset(e.Pos), e.Msg))
		}
	}, mode)
	var toks []scanned
	for {
		pos, tok, lit := s.Scan()
		if tok == EOF {
			return toks, errs
		}
		toks = append(toks, scanned{f.Offset(pos), tok, lit})
	}
}

// tokString renders tokens compactly: literals as text, semicolons as
// ";" or "\n", others by their spelling.
func tokString(toks []scanned) string {
	var b []string
	for _, t := range toks {
		switch {
		case t.tok == SEMI && t.lit == "\n":
			b = append(b, `\n`)
		case t.tok.IsLiteral() || t.tok == COMMENT || t.tok == ILLEGAL:
			b = append(b, t.lit)
		default:
			b = append(b, t.tok.String())
		}
	}
	return strings.Join(b, " ")
}

func TestOperators(t *testing.T) {
	for tok := operatorBeg + 1; tok < operatorEnd; tok++ {
		src := tok.String()
		toks, errs := scanAll(src, 0)
		if len(errs) > 0 || len(toks) < 1 || toks[0].tok != tok {
			t.Errorf("%q: got %v %v", src, toks, errs)
		}
	}
}

func TestKeywords(t *testing.T) {
	for tok := keywordBeg + 1; tok < keywordEnd; tok++ {
		src := tok.String()
		toks, errs := scanAll(src, 0)
		if len(errs) > 0 || len(toks) < 1 || toks[0].tok != tok || toks[0].lit != src {
			t.Errorf("%q: got %v %v", src, toks, errs)
		}
	}
	if Lookup("intro") != IDENT || Lookup("max") != IDENT {
		t.Error("tactic names and max are not keywords")
	}
}

func TestAliases(t *testing.T) {
	for r, tok := range aliases {
		toks, errs := scanAll(string(r), 0)
		if len(errs) > 0 || len(toks) < 1 || toks[0].tok != tok {
			t.Errorf("%q: got %v %v", r, toks, errs)
		}
	}
}

func TestTokens(t *testing.T) {
	tests := []struct{ src, want string }{
		// Longest match.
		{"a<->b", "a <-> b \\n"},
		{"a<-b", "a <- b \\n"},
		{"a<=b", "a <= b \\n"},
		{"a<<b", "a << b \\n"},
		{"a<b", "a < b \\n"},
		{"a->b", "a -> b \\n"},
		{"a-b", "a - b \\n"},
		{"x:=y", "x := y \\n"},
		{"x:y", "x : y \\n"},
		{"...", "..."},
		{"a..b", "a . . b \\n"},
		{"a&&b||c", "a && b || c \\n"},
		{"a&b|c~d^e", "a & b | c ~ d ^ e \\n"},
		{"a>=b>>c>d", "a >= b >> c > d \\n"},
		{"!a!=b==c=d", "! a != b == c = d \\n"},
		{"x*y/z%w", "x * y / z % w \\n"},
		// Unicode aliases are the ASCII tokens.
		{"∀(x ℕ) x ≥ 0 → ¬(x ≠ x)", "forall ( x ℕ ) x >= 0 -> ! ( x != x ) \\n"},
		{"∃ a ∧ b ∨ c ↔ d ← e ≤ f", "exists a && b || c <-> d <- e <= f \\n"},
		// Directives and attributes.
		{"#check x", "#check x \\n"},
		{"@simp\ntheorem", "@simp \\n theorem"},
		{"@priority(10)", "@priority ( 10 ) \\n"},
		// Literals.
		{`"abc" 'a' ` + "`raw`", `"abc" 'a' ` + "`raw` \\n"},
	}
	for _, tt := range tests {
		toks, errs := scanAll(tt.src, 0)
		if got := tokString(toks); got != tt.want || len(errs) > 0 {
			t.Errorf("%q:\ngot  %s %v\nwant %s", tt.src, got, errs, tt.want)
		}
	}
}

func TestSemicolons(t *testing.T) {
	tests := []struct{ src, want string }{
		// After identifiers, literals, and closing brackets.
		{"x\ny", "x \\n y \\n"},
		{"1\n'a'\n\"s\"\n`r`\n", "1 \\n 'a' \\n \"s\" \\n `r` \\n"},
		{"f()\na[1]\n{}\n", "f ( ) \\n a [ 1 ] \\n { } \\n"},
		// After these keywords only.
		{"sorry\nProp\nType\nSort\n", "sorry \\n Prop \\n Type \\n Sort \\n"},
		{"break\ncontinue\nfallthrough\nreturn\n", "break \\n continue \\n fallthrough \\n return \\n"},
		{"func\nif\nLevel\n", "func if Level"},
		// After an attribute, but not after a directive alone.
		{"@simp\n#check\n", "@simp \\n #check"},
		// Not after operators or opening brackets.
		{"a +\nb", "a + b \\n"},
		{"f(\nx,\ny,\n)", "f ( x , y , ) \\n"},
		{"x ->\ny", "x -> y \\n"},
		// Explicit semicolons.
		{"a; b", "a ; b \\n"},
		// At end of file, and only once.
		{"x", "x \\n"},
		{"x\n\n\n", "x \\n"},
		{"", ""},
		// Comments: a line comment, or a general comment with a newline,
		// acts as a newline; a general comment without one, as a space.
		{"x // c\ny", "x \\n y \\n"},
		{"x /* c */ y", "x y \\n"},
		{"x /* c\n */ y", "x \\n y \\n"},
		{"x /* c */\ny", "x \\n y \\n"},
		{"x /* a */ /* b */ // c\ny", "x \\n y \\n"},
		{"x /* a */ /* b */ y", "x y \\n"},
		{"x // c", "x \\n"},
		{"a +// c\nb", "a + b \\n"},
	}
	for _, tt := range tests {
		toks, errs := scanAll(tt.src, 0)
		if got := tokString(toks); got != tt.want || len(errs) > 0 {
			t.Errorf("%q:\ngot  %s %v\nwant %s", tt.src, got, errs, tt.want)
		}
	}
}

func TestComments(t *testing.T) {
	src := "// doc\nx /* a */ y // b\n/* c\nd */"
	toks, errs := scanAll(src, ScanComments)
	want := []scanned{
		{0, COMMENT, "// doc"},
		{7, IDENT, "x"},
		{9, COMMENT, "/* a */"},
		{17, IDENT, "y"},
		{19, SEMI, "\n"},
		{19, COMMENT, "// b"},
		{24, COMMENT, "/* c\nd */"},
	}
	if len(errs) > 0 || fmt.Sprint(toks) != fmt.Sprint(want) {
		t.Errorf("got  %v %v\nwant %v", toks, errs, want)
	}
	_, errs = scanAll("x /* open", 0)
	if fmt.Sprint(errs) != "[2: comment not terminated]" {
		t.Errorf("unterminated comment: got %v", errs)
	}
}

func TestPositionsOfTokens(t *testing.T) {
	src := "\uFEFFpackage p\n\nfunc αβ() {}"
	toks, errs := scanAll(src, 0)
	want := []scanned{
		{3, PACKAGE, "package"},
		{11, IDENT, "p"},
		{12, SEMI, "\n"},
		{14, FUNC, "func"},
		{19, IDENT, "αβ"},
		{23, LPAREN, ""},
		{24, RPAREN, ""},
		{26, LBRACE, ""},
		{27, RBRACE, ""},
		{28, SEMI, "\n"},
	}
	if len(errs) > 0 || fmt.Sprint(toks) != fmt.Sprint(want) {
		t.Errorf("got  %v %v\nwant %v", toks, errs, want)
	}
}

func TestScanErrors(t *testing.T) {
	tests := []struct{ src, want string }{
		{"a\xffb", "[1: invalid UTF-8 encoding]"},
		{"a\uFEFF", "[1: byte order mark not at the start of the file]"},
		{"#1", "[0: invalid character U+0023 '#']"},
		{"@ x", "[0: invalid character U+0040 '@']"},
		{`"abc`, "[0: string literal not terminated]"},
		{"`abc", "[0: raw string literal not terminated]"},
	}
	for _, tt := range tests {
		_, errs := scanAll(tt.src, 0)
		if got := fmt.Sprint(errs); got != tt.want {
			t.Errorf("%q: got %s, want %s", tt.src, got, tt.want)
		}
	}
}

func TestIdentifiers(t *testing.T) {
	// §4.4: each is one identifier.
	for _, id := range []string{
		"a", "_x9", "natAdd", "αβ", "x₁", "aₙ", "h'", "ih''", "Gödel", "лемма",
		"ℕ", "ℵ", "ℓ", "𝔤", "𝟙", "théorème", "доказательство", "ŋỹ", "ἀ", "_",
	} {
		toks, errs := scanAll(id, 0)
		if len(errs) > 0 || len(toks) != 2 || toks[0].tok != IDENT || toks[0].lit != id {
			t.Errorf("%q: got %v %v", id, toks, errs)
		}
	}
	tests := []struct{ src, want string }{
		{"f('a')", "f ( 'a' ) \\n"},
		{"f(a')", "f ( a' ) \\n"},
		{"f(a', 'b')", "f ( a' , 'b' ) \\n"},
		{"x' y", "x' y \\n"},
		{"Aᵀ", "A ᵀ \\n"}, // modifier letters are kept for postfix notation
	}
	for _, tt := range tests {
		toks, _ := scanAll(tt.src, 0)
		if got := tokString(toks); got != tt.want {
			t.Errorf("%q:\ngot  %s\nwant %s", tt.src, got, tt.want)
		}
	}
}

func TestIdentifierErrors(t *testing.T) {
	tests := []struct{ src, toks, errs string }{
		// Letters outside the allowed scripts (§3.1).
		{"数", "数 \\n", "[0: letter U+6570 '数' not allowed in identifiers]"},
		{"x数y", "x数y \\n", "[1: letter U+6570 '数' not allowed in identifiers]"},
		{"Ａ", "Ａ \\n", "[0: letter U+FF21 'Ａ' not allowed in identifiers]"},
		{"\u2126", "\u2126 \\n", "[0: letter U+2126 '\u2126' not allowed in identifiers]"},
		{"\u212A", "\u212A \\n", "[0: letter U+212A '\u212A' not allowed in identifiers]"},
		{"ª", "ª \\n", "[0: letter U+00AA 'ª' not allowed in identifiers]"},
		{"ᵀ", "ᵀ", "[0: invalid character U+1D40 'ᵀ']"},
		{"₁", "₁", "[0: invalid character U+2081 '₁']"},
		// A prime must not be followed by a letter, digit, or subscript (§4.4).
		{"x'a'", "x'a' \\n", "[2: U+0061 'a' after a prime in an identifier]"},
		{"x''a'", "x''a' \\n", "[3: U+0061 'a' after a prime in an identifier]"},
		{"x'1", "x'1 \\n", "[2: U+0031 '1' after a prime in an identifier]"},
		{"x'₁", "x'₁ \\n", "[2: U+2081 '₁' after a prime in an identifier]"},
		// Reserved and unknown characters (§4.6).
		{"x?", "x ? \\n", "[1: invalid character U+003F '?']"},
		{"$", "$", "[0: invalid character U+0024 '$']"},
		{`\`, `\`, `[0: invalid character U+005C '\']`},
		{"f ∘ g", "f ∘ g \\n", "[2: invalid character U+2218 '∘']"},
		{"℘", "℘", "[0: invalid character U+2118 '℘']"},
	}
	for _, tt := range tests {
		toks, errs := scanAll(tt.src, 0)
		if got := tokString(toks); got != tt.toks || fmt.Sprint(errs) != tt.errs {
			t.Errorf("%q:\ngot  %s %v\nwant %s %s", tt.src, got, errs, tt.toks, tt.errs)
		}
	}
}

func TestIntLiterals(t *testing.T) {
	tests := []struct{ src, value string }{
		{"0", "0"},
		{"42", "42"},
		{"4_294_967_296", "4294967296"},
		{"0b1011", "11"},
		{"0B_1", "1"},
		{"0o755", "493"},
		{"0O7", "7"},
		{"0xFF", "255"},
		{"0x_ff_ff", "65535"},
		{"123456789012345678901234567890", "123456789012345678901234567890"},
	}
	for _, tt := range tests {
		toks, errs := scanAll(tt.src, 0)
		if len(errs) > 0 || len(toks) != 2 || toks[0].tok != INT || toks[0].lit != tt.src {
			t.Errorf("%q: got %v %v", tt.src, toks, errs)
			continue
		}
		if v := IntValue(tt.src).String(); v != tt.value {
			t.Errorf("%q: value %s, want %s", tt.src, v, tt.value)
		}
	}
}

func TestCharAndStringLiterals(t *testing.T) {
	chars := []struct {
		src  string
		want rune
	}{
		{`'a'`, 'a'},
		{`'ж'`, 'ж'},
		{`'\n'`, '\n'},
		{`'\''`, '\''},
		{`'\"'`, '"'},
		{`'\\'`, '\\'},
		{`'\x41'`, 'A'},
		{`'\xff'`, 0xff},
		{`'\101'`, 'A'},
		{`'\u00e9'`, 'é'},
		{`'\U0001D524'`, '𝔤'},
	}
	for _, tt := range chars {
		toks, errs := scanAll(tt.src, 0)
		if len(errs) > 0 || len(toks) != 2 || toks[0].tok != CHAR {
			t.Errorf("%s: got %v %v", tt.src, toks, errs)
			continue
		}
		if v := CharValue(tt.src); v != tt.want {
			t.Errorf("%s: value %q, want %q", tt.src, v, tt.want)
		}
	}
	strs := []struct{ src, want string }{
		{`""`, ""},
		{`"abc"`, "abc"},
		{`"a\tb\n"`, "a\tb\n"},
		{`"\"q\" \'"`, `"q" '`},
		{`"\xe2\x84\x95"`, "ℕ"},
		{`"\u2115\U0001D524"`, "ℕ𝔤"},
		{`"\377"`, "\xff"},
		{"`raw\\n`", `raw\n`},
		{"`a\r\nb`", "a\nb"},
		{"`multi\nline`", "multi\nline"},
	}
	for _, tt := range strs {
		toks, errs := scanAll(tt.src, 0)
		if len(errs) > 0 || len(toks) != 2 || toks[0].tok != STRING || toks[0].lit != tt.src {
			t.Errorf("%q: got %v %v", tt.src, toks, errs)
			continue
		}
		if v := StringValue(tt.src); v != tt.want {
			t.Errorf("%q: value %q, want %q", tt.src, v, tt.want)
		}
	}
}

func TestLiteralErrors(t *testing.T) {
	tests := []struct{ src, toks, errs string }{
		// No legacy octal, no floating point (§4.7).
		{"0755", "0755 \\n", "[0: legacy octal literal 0755 is not supported: use 0o755]"},
		{"1.5", "1.5 \\n", "[0: floating-point literal 1.5 is not supported]"},
		{"1e9", "1e9 \\n", "[0: floating-point literal 1e9 is not supported]"},
		{"2.5e-3", "2.5e-3 \\n", "[0: floating-point literal 2.5e-3 is not supported]"},
		{"0x1p4", "0x1p4 \\n", "[0: floating-point literal 0x1p4 is not supported]"},
		{"x.1", "x . 1 \\n", "[]"},
		{"1.x", "1 . x \\n", "[]"},
		{"12ab", "12 ab \\n", "[]"},
		{"0x", "0x \\n", "[0: hexadecimal literal has no digits]"},
		{"0b102", "0b102 \\n", "[4: invalid digit '2' in binary literal]"},
		{"0o8", "0o8 \\n", "[2: invalid digit '8' in octal literal]"},
		{"1__2", "1__2 \\n", "[1: '_' must separate successive digits]"},
		{"1_", "1_ \\n", "[1: '_' must separate successive digits]"},
		{"0x__1", "0x__1 \\n", "[3: '_' must separate successive digits]"},
		// Character literals (§4.8).
		{"''", "'' \\n", "[0: empty character literal]"},
		{"'ab'", "'ab' \\n", "[0: more than one character in character literal]"},
		{"'a", "'a \\n", "[0: character literal not terminated]"},
		{`'\q'`, `'\q' \n`, "[1: unknown escape sequence]"},
		{`'\x4'`, `'\x4' \n`, "[4: invalid character U+0027 ''' in escape sequence]"},
		{`'\400'`, `'\400' \n`, "[1: escape sequence is invalid Unicode code point]"},
		{`'\uD800'`, `'\uD800' \n`, "[1: escape sequence is invalid Unicode code point]"},
		{`'\U00110000'`, `'\U00110000' \n`, "[1: escape sequence is invalid Unicode code point]"},
		// Strings (§4.9).
		{"\"a\nb\"", "\"a \\n b \" \\n", "[0: string literal not terminated 4: string literal not terminated]"},
		{`"\z"`, `"\z" \n`, "[1: unknown escape sequence]"},
	}
	for _, tt := range tests {
		toks, errs := scanAll(tt.src, 0)
		if got := tokString(toks); got != tt.toks || fmt.Sprint(errs) != tt.errs {
			t.Errorf("%q:\ngot  %s %v\nwant %s %s", tt.src, got, errs, tt.toks, tt.errs)
		}
	}
	// The values of malformed literals do not panic.
	for _, lit := range []string{"'", "'\\x'", "'\\", "\"", "\"\\u12\"", "`"} {
		CharValue(lit)
		StringValue(lit)
	}
}

// TestLexicalErrorsFile scans examples/errors/lexical.gp and matches the
// errors against its ERROR comments.
func TestLexicalErrorsFile(t *testing.T) {
	fset := NewFileSet()
	f, err := ReadFile(fset, "../examples/errors/lexical.gp")
	if err != nil {
		t.Fatal(err)
	}
	want := map[int]*regexp.Regexp{}
	for n := 1; n <= f.LineCount(); n++ {
		if m := regexp.MustCompile(`// ERROR "(.*)"`).FindSubmatch(f.Line(n)); m != nil {
			want[n] = regexp.MustCompile(string(m[1]))
		}
	}
	got := map[int]string{}
	var s Scanner
	s.Init(f, func(e *Error) {
		got[fset.Position(e.Pos).Line] = e.Msg
	}, 0)
	for {
		if _, tok, _ := s.Scan(); tok == EOF {
			break
		}
	}
	for line, re := range want {
		if !re.MatchString(got[line]) {
			t.Errorf("line %d: got %q, want match for %q", line, got[line], re)
		}
	}
	for line, msg := range got {
		if want[line] == nil {
			t.Errorf("line %d: unexpected error %q", line, msg)
		}
	}
}
