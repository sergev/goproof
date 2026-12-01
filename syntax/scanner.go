package syntax

import (
	"fmt"
	"unicode"
	"unicode/utf8"
)

// An ErrorHandler receives lexical errors.
type ErrorHandler func(pos Pos, msg string)

// Mode controls the scanner.
type Mode uint

const (
	ScanComments Mode = 1 << iota // return comments as COMMENT tokens
)

// A Scanner breaks a source file into tokens (spec §4).
type Scanner struct {
	file *File
	src  []byte
	err  ErrorHandler
	mode Mode

	ch       rune // current character, or -1 at end of file
	offset   int  // offset of ch
	rdOffset int  // offset after ch

	insertSemi bool // insert a semicolon before the next newline

	ErrorCount int
}

const eof = -1

// Init prepares s to scan f. Errors go to err, which may be nil.
func (s *Scanner) Init(f *File, err ErrorHandler, mode Mode) {
	*s = Scanner{file: f, src: f.src, err: err, mode: mode, ch: ' '}
	s.next()
	if s.ch == 0xFEFF {
		s.next() // a leading BOM is ignored (§3)
	}
}

func (s *Scanner) error(off int, msg string) {
	if s.err != nil {
		s.err(s.file.Pos(off), msg)
	}
	s.ErrorCount++
}

func (s *Scanner) errorf(off int, format string, args ...any) {
	s.error(off, fmt.Sprintf(format, args...))
}

// next reads the next character into s.ch.
func (s *Scanner) next() {
	if s.rdOffset >= len(s.src) {
		s.offset = len(s.src)
		s.ch = eof
		return
	}
	s.offset = s.rdOffset
	r, w := rune(s.src[s.rdOffset]), 1
	if r >= utf8.RuneSelf {
		r, w = utf8.DecodeRune(s.src[s.rdOffset:])
		if r == utf8.RuneError && w == 1 {
			s.error(s.offset, "invalid UTF-8 encoding")
		} else if r == 0xFEFF && s.offset > 0 {
			s.error(s.offset, "byte order mark not at the start of the file")
		}
	}
	s.rdOffset += w
	s.ch = r
}

// peek returns the byte after s.ch, or 0.
func (s *Scanner) peek() byte {
	if s.rdOffset < len(s.src) {
		return s.src[s.rdOffset]
	}
	return 0
}

func (s *Scanner) skipWhitespace() {
	for s.ch == ' ' || s.ch == '\t' || s.ch == '\r' || s.ch == '\n' && !s.insertSemi {
		s.next()
	}
}

// Scan returns the next token, its position, and its literal text. The
// text is the source text for literals, directives, attributes, and
// comments; "\n" for a semicolon inserted at a newline or end of file; and
// empty otherwise. Operators written in Unicode (§4.6) are returned as the
// tokens of their ASCII forms.
func (s *Scanner) Scan() (pos Pos, tok Token, lit string) {
scanAgain:
	s.skipWhitespace()
	off := s.offset
	pos = s.file.Pos(off)
	insertSemi := false

	switch ch := s.ch; {
	case isLetter(ch) || isForeignLetter(ch):
		lit = s.scanIdentifier()
		tok = Lookup(lit)
		switch tok {
		case IDENT, BREAK, CONTINUE, FALLTHROUGH, RETURN, SORRY, PROP, TYPEU, SORT:
			insertSemi = true
		}
	case isDecimal(ch):
		insertSemi = true
		tok, lit = s.scanNumber()
	default:
		s.next()
		switch ch {
		case eof:
			if s.insertSemi {
				s.insertSemi = false
				return pos, SEMI, "\n"
			}
			tok = EOF
		case '\n':
			s.insertSemi = false
			return pos, SEMI, "\n"
		case '"':
			insertSemi = true
			tok, lit = STRING, s.scanString(off)
		case '`':
			insertSemi = true
			tok, lit = STRING, s.scanRawString(off)
		case '\'':
			insertSemi = true
			tok, lit = CHAR, s.scanChar(off)
		case ':':
			tok = s.switch2(COLON, '=', DEFINE)
		case '.':
			tok = PERIOD
			if s.ch == '.' && s.peek() == '.' {
				s.next()
				s.next()
				tok = ELLIPSIS
			}
		case ',':
			tok = COMMA
		case ';':
			tok, lit = SEMI, ";"
		case '(':
			tok = LPAREN
		case ')':
			insertSemi = true
			tok = RPAREN
		case '[':
			tok = LBRACK
		case ']':
			insertSemi = true
			tok = RBRACK
		case '{':
			tok = LBRACE
		case '}':
			insertSemi = true
			tok = RBRACE
		case '+':
			tok = ADD
		case '-':
			tok = s.switch2(SUB, '>', ARROW)
		case '*':
			tok = MUL
		case '/':
			if s.ch == '/' || s.ch == '*' {
				if s.insertSemi && s.findLineEnd() {
					// The comment acts as a newline: insert the semicolon
					// first, and scan the comment again.
					s.ch = '/'
					s.offset = off
					s.rdOffset = off + 1
					s.insertSemi = false
					return pos, SEMI, "\n"
				}
				lit = s.scanComment(off)
				if s.mode&ScanComments == 0 {
					goto scanAgain
				}
				return pos, COMMENT, lit
			}
			tok = QUO
		case '%':
			tok = REM
		case '^':
			tok = POW
		case '~':
			tok = TILDE
		case '<':
			switch s.ch {
			case '<':
				s.next()
				tok = SHL
			case '=':
				s.next()
				tok = LEQ
			case '-':
				s.next()
				tok = s.switch2(LARROW, '>', IFF)
			default:
				tok = LSS
			}
		case '>':
			switch s.ch {
			case '>':
				s.next()
				tok = SHR
			case '=':
				s.next()
				tok = GEQ
			default:
				tok = GTR
			}
		case '=':
			tok = s.switch2(ASSIGN, '=', EQL)
		case '!':
			tok = s.switch2(NOT, '=', NEQ)
		case '&':
			tok = s.switch2(AND, '&', LAND)
		case '|':
			tok = s.switch2(OR, '|', LOR)
		case '#':
			tok, lit = s.scanMarked(off, DIRECTIVE)
		case '@':
			tok, lit = s.scanMarked(off, ATTRIBUTE)
			insertSemi = tok == ATTRIBUTE
		default:
			if t, ok := aliases[ch]; ok {
				tok = t
				break
			}
			if ch != utf8.RuneError && ch != 0xFEFF { // already reported
				s.errorf(off, "invalid character %#U", ch)
			}
			insertSemi = s.insertSemi // the error does not change the line
			tok, lit = ILLEGAL, string(ch)
		}
	}
	s.insertSemi = insertSemi
	return pos, tok, lit
}

// switch2 returns tok2 and consumes s.ch if it is ch2, and tok1 otherwise.
func (s *Scanner) switch2(tok1 Token, ch2 rune, tok2 Token) Token {
	if s.ch == ch2 {
		s.next()
		return tok2
	}
	return tok1
}

// scanMarked scans a directive or attribute after its # or @ (§4.10, §4.11).
func (s *Scanner) scanMarked(off int, tok Token) (Token, string) {
	if !isLetter(s.ch) {
		s.errorf(off, "invalid character %#U", rune(s.src[off]))
		return ILLEGAL, string(s.src[off : off+1])
	}
	s.scanIdentifier()
	return tok, string(s.src[off:s.offset])
}

// scanComment scans a comment after its first '/'.
func (s *Scanner) scanComment(off int) string {
	if s.ch == '/' {
		for s.ch != '\n' && s.ch != eof {
			s.next()
		}
		return string(s.src[off:s.offset])
	}
	s.next() // '*'
	for {
		if s.ch == eof {
			s.error(off, "comment not terminated")
			break
		}
		ch := s.ch
		s.next()
		if ch == '*' && s.ch == '/' {
			s.next()
			break
		}
	}
	return string(s.src[off:s.offset])
}

// findLineEnd reports whether the comments starting at s.ch, possibly
// several general comments, extend to the end of the line, so that the
// semicolon rule applies before them. s.ch is the character after the
// first '/'. The scanner state is not changed.
func (s *Scanner) findLineEnd() bool {
	src := s.src
	i := s.offset - 1 // at the first '/'
	for i+1 < len(src) && src[i] == '/' {
		switch src[i+1] {
		case '/':
			return true
		case '*':
			j := i + 2
			for ; j+1 < len(src) && !(src[j] == '*' && src[j+1] == '/'); j++ {
				if src[j] == '\n' {
					return true
				}
			}
			if j+1 >= len(src) {
				return true // not terminated
			}
			i = j + 2
		default:
			return false
		}
		for i < len(src) && (src[i] == ' ' || src[i] == '\t' || src[i] == '\r') {
			i++
		}
		if i >= len(src) || src[i] == '\n' {
			return true
		}
	}
	return false
}

// scanIdentifier scans an identifier (§4.4): a letter, then letters,
// digits, and subscripts, then primes. Letters that are not allowed in
// identifiers are reported and kept in the identifier, and so are letters
// and digits after a prime.
func (s *Scanner) scanIdentifier() string {
	off := s.offset
	for {
		switch {
		case isLetter(s.ch) || isDecimal(s.ch) || isSubscript(s.ch):
		case isForeignLetter(s.ch):
			s.errorf(s.offset, "letter %#U not allowed in identifiers", s.ch)
		default:
			goto primes
		}
		s.next()
	}
primes:
	for s.ch == '\'' {
		s.next()
	}
	if s.src[s.offset-1] == '\'' && (isLetter(s.ch) || isDecimal(s.ch) || isSubscript(s.ch) || isForeignLetter(s.ch)) {
		s.errorf(s.offset, "%#U after a prime in an identifier", s.ch)
		for isLetter(s.ch) || isDecimal(s.ch) || isSubscript(s.ch) || isForeignLetter(s.ch) || s.ch == '\'' {
			s.next()
		}
	}
	return string(s.src[off:s.offset])
}

func (s *Scanner) scanNumber() (Token, string) {
	off := s.offset
	for isDecimal(s.ch) {
		s.next()
	}
	return INT, string(s.src[off:s.offset])
}

// scanString scans an interpreted string after its opening quote.
func (s *Scanner) scanString(off int) string {
	for s.ch != '"' {
		if s.ch == '\n' || s.ch == eof {
			s.error(off, "string literal not terminated")
			return string(s.src[off:s.offset])
		}
		if s.ch == '\\' {
			s.next()
		}
		s.next()
	}
	s.next()
	return string(s.src[off:s.offset])
}

// scanRawString scans a raw string after its opening back quote.
func (s *Scanner) scanRawString(off int) string {
	for s.ch != '`' {
		if s.ch == eof {
			s.error(off, "raw string literal not terminated")
			return string(s.src[off:s.offset])
		}
		s.next()
	}
	s.next()
	return string(s.src[off:s.offset])
}

// scanChar scans a character literal after its opening quote.
func (s *Scanner) scanChar(off int) string {
	for s.ch != '\'' {
		if s.ch == '\n' || s.ch == eof {
			s.error(off, "character literal not terminated")
			return string(s.src[off:s.offset])
		}
		if s.ch == '\\' {
			s.next()
		}
		s.next()
	}
	s.next()
	return string(s.src[off:s.offset])
}

// isLetter reports whether ch is a letter by the rule of §3.1.
func isLetter(ch rune) bool {
	if ch < utf8.RuneSelf {
		return 'a' <= ch && ch <= 'z' || 'A' <= ch && ch <= 'Z' || ch == '_'
	}
	switch {
	case ch == 'ª' || ch == 'º' || ch == '\u2126' || ch == '\u212A' || ch == '\u212B':
		return false // ordinal indicators; Ohm, Kelvin, and Angstrom signs
	case 0xFF21 <= ch && ch <= 0xFF5A:
		return false // fullwidth Latin
	case 0x2100 <= ch && ch <= 0x214F:
		return unicode.In(ch, unicode.Lu, unicode.Ll, unicode.Lt, unicode.Lo) // Letterlike Symbols
	case 0x1D400 <= ch && ch <= 0x1D7FF:
		return unicode.In(ch, unicode.Lu, unicode.Ll, unicode.Nd) // Mathematical Alphanumeric Symbols
	}
	return unicode.In(ch, unicode.Lu, unicode.Ll, unicode.Lt, unicode.Lo) &&
		unicode.In(ch, unicode.Latin, unicode.Greek, unicode.Cyrillic)
}

// isForeignLetter reports whether ch is a letter that identifiers may not
// contain, other than a modifier letter, which is an invalid character.
func isForeignLetter(ch rune) bool {
	return ch >= utf8.RuneSelf && unicode.IsLetter(ch) && !isLetter(ch) && !unicode.Is(unicode.Lm, ch)
}

// isSubscript reports whether ch is ₀ … ₉ or ₐ … ₜ.
func isSubscript(ch rune) bool {
	return 0x2080 <= ch && ch <= 0x2089 || 0x2090 <= ch && ch <= 0x209C
}

func isDecimal(ch rune) bool { return '0' <= ch && ch <= '9' }
