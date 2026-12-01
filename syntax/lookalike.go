package syntax

import (
	"strings"
	"unicode"
)

//go:generate go run gen_confusables.go

// Skeleton returns the skeleton of an identifier by UTS #39: two
// identifiers that look the same have the same skeleton (spec §4.4.1).
func Skeleton(name string) string {
	var b strings.Builder
	for _, r := range name {
		if s, ok := skeletons[r]; ok {
			b.WriteString(s)
		} else {
			b.WriteRune(r)
		}
	}
	return b.String()
}

// mixedScripts describes how an identifier mixes Cyrillic with Latin or
// Greek letters, or returns "" (§4.4.1, rule 1). Letterlike and
// mathematical letters, and subscripts, count toward no script.
func mixedScripts(name string) string {
	var cyrillic, latin, greek bool
	for _, r := range name {
		switch {
		case isSubscript(r), 0x2100 <= r && r <= 0x214F, 0x1D400 <= r && r <= 0x1D7FF:
		case unicode.Is(unicode.Cyrillic, r):
			cyrillic = true
		case unicode.Is(unicode.Latin, r):
			latin = true
		case unicode.Is(unicode.Greek, r):
			greek = true
		}
	}
	switch {
	case !cyrillic:
		return ""
	case latin && greek:
		return "Latin and Greek"
	case latin:
		return "Latin"
	case greek:
		return "Greek"
	}
	return ""
}
