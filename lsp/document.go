package lsp

import (
	"net/url"
	"path/filepath"
	"runtime"
	"strings"
	"unicode/utf8"
)

// Position is a position in LSP: a line and a character, both from 0. A
// character counts UTF-16 code units, or bytes with the utf-8 encoding.
type Position struct {
	Line      int `json:"line"`
	Character int `json:"character"`
}

// Range is a span from Start to End, excluding End.
type Range struct {
	Start Position `json:"start"`
	End   Position `json:"end"`
}

// Position encodings (§3.1 of doc/Editor.md).
const (
	encUTF16 = "utf-16"
	encUTF8  = "utf-8"
)

// Document is an open document.
type Document struct {
	URI     string
	Path    string // the file it is, or "" if not a file
	Version int
	Text    string
	lines   []int // the offset of each line's start
}

func newDocument(uri string, version int, text string) *Document {
	d := &Document{URI: uri, Path: uriPath(uri), Version: version}
	d.setText(text)
	return d
}

// textDocument returns a document of text, for positions in it.
func textDocument(text string) *Document {
	d := &Document{}
	d.setText(text)
	return d
}

func (d *Document) setText(text string) {
	d.Text = text
	d.lines = append(d.lines[:0], 0)
	for i := 0; i < len(text); i++ {
		switch text[i] {
		case '\n':
			d.lines = append(d.lines, i+1)
		case '\r':
			if i+1 < len(text) && text[i+1] == '\n' {
				i++
			}
			d.lines = append(d.lines, i+1)
		}
	}
}

// lineEnd returns the offset of the end of line n, before its newline.
func (d *Document) lineEnd(n int) int {
	if n+1 >= len(d.lines) {
		return len(d.Text)
	}
	end := d.lines[n+1] - 1
	if end > d.lines[n] && d.Text[end] == '\n' && d.Text[end-1] == '\r' {
		end--
	}
	return end
}

// Offset returns the byte offset of p, clamped to the document and to
// the line: a character past its end means the end, as LSP says.
func (d *Document) Offset(p Position, enc string) int {
	if p.Line < 0 {
		return 0
	}
	if p.Line >= len(d.lines) {
		return len(d.Text)
	}
	start, end := d.lines[p.Line], d.lineEnd(p.Line)
	if enc == encUTF8 {
		return start + max(0, min(p.Character, end-start))
	}
	units, i := 0, start
	for i < end && units < p.Character {
		r, size := utf8.DecodeRuneInString(d.Text[i:end])
		u := 1
		if r >= 0x10000 {
			u = 2
		}
		if units+u > p.Character {
			break // inside a surrogate pair: the character's start
		}
		units += u
		i += size
	}
	return i
}

// Position returns the position of a byte offset. An offset inside a
// character or a line break counts as the character's or line's start.
func (d *Document) Position(off int, enc string) Position {
	off = max(0, min(off, len(d.Text)))
	line := 0
	lo, hi := 0, len(d.lines)
	for lo < hi { // the last line that starts at or before off
		m := (lo + hi) / 2
		if d.lines[m] <= off {
			line, lo = m, m+1
		} else {
			hi = m
		}
	}
	start := d.lines[line]
	off = min(off, d.lineEnd(line))
	if enc == encUTF8 {
		return Position{line, off - start}
	}
	units := 0
	for i := start; i < off; {
		r, size := utf8.DecodeRuneInString(d.Text[i:])
		if i+size > off {
			break
		}
		if r >= 0x10000 {
			units += 2
		} else {
			units++
		}
		i += size
	}
	return Position{line, units}
}

// apply replaces the text in r, or the whole text if r is nil.
func (d *Document) apply(r *Range, text string, enc string) {
	if r == nil {
		d.setText(text)
		return
	}
	from, to := d.Offset(r.Start, enc), d.Offset(r.End, enc)
	if to < from {
		from, to = to, from
	}
	d.setText(d.Text[:from] + text + d.Text[to:])
}

// uriPath returns the file path of a file URI, or "".
func uriPath(uri string) string {
	u, err := url.Parse(uri)
	if err != nil || u.Scheme != "file" {
		return ""
	}
	p := u.Path
	if runtime.GOOS == "windows" {
		p = strings.TrimPrefix(p, "/")
	}
	return filepath.Clean(filepath.FromSlash(p))
}

// pathURI returns the file URI of a path.
func pathURI(path string) string {
	abs, err := filepath.Abs(path)
	if err != nil {
		abs = path
	}
	p := filepath.ToSlash(abs)
	if !strings.HasPrefix(p, "/") {
		p = "/" + p
	}
	return (&url.URL{Scheme: "file", Path: p}).String()
}
