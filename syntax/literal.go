package syntax

import (
	"math/big"
	"strings"
	"unicode"
	"unicode/utf8"
)

// scanNumber scans an integer literal (§4.7). Legacy octal and
// floating-point literals are reported, and scanned as one token.
func (s *Scanner) scanNumber() (Token, string) {
	off := s.offset
	base, prefix := 10, rune(0)
	if s.ch == '0' {
		s.next()
		switch lower(s.ch) {
		case 'x':
			base, prefix = 16, 'x'
		case 'o':
			base, prefix = 8, 'o'
		case 'b':
			base, prefix = 2, 'b'
		}
		if prefix != 0 {
			s.next()
		}
	}
	invalid := -1 // offset of the first digit not in base
	digit := isDecimal
	if base == 16 {
		digit = isHex
	}
	for digit(s.ch) || s.ch == '_' {
		if s.ch != '_' && digitVal(s.ch) >= base && invalid < 0 {
			invalid = s.offset
		}
		s.next()
	}
	lit := string(s.src[off:s.offset])
	isFloat := s.ch == '.' && isDecimal(rune(s.peek())) ||
		base == 10 && lower(s.ch) == 'e' || base == 16 && lower(s.ch) == 'p'
	switch {
	case isFloat:
		for isHex(s.ch) || s.ch == '_' || s.ch == '.' || lower(s.ch) == 'p' ||
			(s.ch == '+' || s.ch == '-') && strings.ContainsRune("eEpP", rune(s.src[s.offset-1])) {
			s.next()
		}
		lit = string(s.src[off:s.offset])
		s.errorf(off, "floating-point literal %s is not supported", lit)
	case prefix != 0 && !strings.ContainsFunc(lit[2:], func(r rune) bool { return r != '_' }):
		s.errorf(off, "%s literal has no digits", baseName(base))
	case invalid >= 0:
		s.errorf(invalid, "invalid digit %q in %s literal", s.src[invalid], baseName(base))
	case base == 10 && len(lit) > 1 && lit[0] == '0':
		s.errorf(off, "legacy octal literal %s is not supported: use 0o%s", lit, strings.TrimLeft(lit, "0_"))
	default:
		if i := invalidSep(lit); i >= 0 {
			s.error(off+i, "'_' must separate successive digits")
		}
	}
	return INT, lit
}

func baseName(base int) string {
	switch base {
	case 2:
		return "binary"
	case 8:
		return "octal"
	case 16:
		return "hexadecimal"
	}
	return "decimal"
}

// invalidSep returns the index of the first '_' in lit that does not
// separate two digits, or a base prefix from a digit, or -1.
func invalidSep(lit string) int {
	i, prevDigit := 0, false
	if len(lit) >= 2 && lit[0] == '0' && strings.ContainsRune("xXoObB", rune(lit[1])) {
		i, prevDigit = 2, true // a prefix counts as a digit
		if i < len(lit) && lit[i] == '_' {
			i, prevDigit = i+1, false
		}
	}
	for ; i < len(lit); i++ {
		if lit[i] == '_' {
			if !prevDigit || i+1 >= len(lit) || lit[i+1] == '_' {
				return i
			}
			prevDigit = false
		} else {
			prevDigit = true
		}
	}
	return -1
}

func lower(ch rune) rune { return ('a' - 'A') | ch }
func isHex(ch rune) bool { return isDecimal(ch) || 'a' <= lower(ch) && lower(ch) <= 'f' }
func digitVal(ch rune) int {
	switch {
	case isDecimal(ch):
		return int(ch - '0')
	case 'a' <= lower(ch) && lower(ch) <= 'f':
		return int(lower(ch) - 'a' + 10)
	}
	return 16
}

// scanEscape scans an escape sequence after its backslash (§4.8). It
// reports whether the sequence is valid.
func (s *Scanner) scanEscape() bool {
	off := s.offset - 1
	var n int
	var base, max uint32
	switch s.ch {
	case 'a', 'b', 'f', 'n', 'r', 't', 'v', '\\', '\'', '"':
		s.next()
		return true
	case '0', '1', '2', '3', '4', '5', '6', '7':
		n, base, max = 3, 8, 255
	case 'x':
		s.next()
		n, base, max = 2, 16, 255
	case 'u':
		s.next()
		n, base, max = 4, 16, unicode.MaxRune
	case 'U':
		s.next()
		n, base, max = 8, 16, unicode.MaxRune
	default:
		if s.ch == eof || s.ch == '\n' {
			s.error(off, "escape sequence not terminated")
		} else {
			s.error(off, "unknown escape sequence")
		}
		return false
	}
	var x uint32
	for ; n > 0; n-- {
		d := uint32(digitVal(s.ch))
		if d >= base {
			if s.ch == eof || s.ch == '\n' {
				s.error(off, "escape sequence not terminated")
			} else {
				s.errorf(s.offset, "invalid character %#U in escape sequence", s.ch)
			}
			return false
		}
		x = x*base + d
		s.next()
	}
	if x > max || 0xD800 <= x && x < 0xE000 {
		s.error(off, "escape sequence is invalid Unicode code point")
		return false
	}
	return true
}

// scanChar scans a character literal after its opening quote.
func (s *Scanner) scanChar(off int) string {
	n, valid := 0, true
	for s.ch != '\'' {
		if s.ch == '\n' || s.ch == eof {
			s.error(off, "character literal not terminated")
			return string(s.src[off:s.offset])
		}
		if s.ch == '\\' {
			s.next()
			valid = s.scanEscape() && valid
		} else {
			s.next()
		}
		n++
	}
	s.next()
	if valid && n != 1 {
		if n == 0 {
			s.error(off, "empty character literal")
		} else {
			s.error(off, "more than one character in character literal")
		}
	}
	return string(s.src[off:s.offset])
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
			s.scanEscape()
		} else {
			s.next()
		}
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

// IntValue returns the value of an integer literal that the scanner
// accepted.
func IntValue(lit string) *big.Int {
	v, ok := new(big.Int).SetString(lit, 0)
	if !ok {
		return new(big.Int)
	}
	return v
}

// CharValue returns the value of a character literal that the scanner
// accepted.
func CharValue(lit string) rune {
	if len(lit) < 3 {
		return utf8.RuneError
	}
	r, _, _ := decodeChar(lit[1 : len(lit)-1])
	return r
}

// StringValue returns the value of a string literal that the scanner
// accepted. Carriage returns are removed from raw strings (§4.9).
func StringValue(lit string) string {
	if len(lit) < 2 {
		return ""
	}
	if lit[0] == '`' {
		return strings.ReplaceAll(lit[1:len(lit)-1], "\r", "")
	}
	var b strings.Builder
	for s := lit[1 : len(lit)-1]; len(s) > 0; {
		r, isByte, n := decodeChar(s)
		if isByte {
			b.WriteByte(byte(r))
		} else {
			b.WriteRune(r)
		}
		s = s[n:]
	}
	return b.String()
}

// decodeChar decodes the first character or escape sequence of s (§4.8).
// Octal and \x escapes give bytes. It returns the value, whether it is a
// byte, and the length decoded.
func decodeChar(s string) (r rune, isByte bool, n int) {
	if s[0] != '\\' {
		r, n = utf8.DecodeRuneInString(s)
		return r, false, n
	}
	if len(s) < 2 {
		return utf8.RuneError, false, len(s)
	}
	need := map[byte]int{'x': 4, 'u': 6, 'U': 10}[s[1]]
	if need == 0 && '0' <= s[1] && s[1] <= '7' {
		need = 4
	}
	if len(s) < need {
		return utf8.RuneError, false, len(s)
	}
	switch c := s[1]; c {
	case 'a':
		return '\a', false, 2
	case 'b':
		return '\b', false, 2
	case 'f':
		return '\f', false, 2
	case 'n':
		return '\n', false, 2
	case 'r':
		return '\r', false, 2
	case 't':
		return '\t', false, 2
	case 'v':
		return '\v', false, 2
	case 'x':
		return digits(s[2:4], 16), true, 4
	case 'u':
		return digits(s[2:6], 16), false, 6
	case 'U':
		return digits(s[2:10], 16), false, 10
	case '\\', '\'', '"':
		return rune(c), false, 2
	default:
		return digits(s[1:4], 8), true, 4
	}
}

func digits(s string, base int) rune {
	var x rune
	for _, d := range s {
		x = x*rune(base) + rune(digitVal(d))
	}
	return x
}
