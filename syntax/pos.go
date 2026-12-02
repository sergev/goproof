package syntax

import (
	"fmt"
	"slices"
	"sort"
	"unicode/utf8"
)

// Pos is a compact source position: an offset into a FileSet. NoPos (0)
// means no position.
type Pos int32

const NoPos Pos = 0

// IsValid reports whether p is a position.
func (p Pos) IsValid() bool { return p != NoPos }

// Position is a decoded source position. Line and Column start at 1, and
// Column counts Unicode code points (spec Appendix B).
type Position struct {
	Filename string
	Offset   int // byte offset in the file
	Line     int
	Column   int
}

// IsValid reports whether the position is known.
func (p Position) IsValid() bool { return p.Line > 0 }

// String returns "file:line:column", or "file" or "-" when parts are unknown.
func (p Position) String() string {
	s := p.Filename
	if p.IsValid() {
		if s != "" {
			s += ":"
		}
		s += fmt.Sprintf("%d:%d", p.Line, p.Column)
	}
	if s == "" {
		s = "-"
	}
	return s
}

// A File is a source file in a FileSet.
type File struct {
	name  string
	base  int // Pos of offset 0
	src   []byte
	lines []int // offset of the start of each line
}

const bom = "\xef\xbb\xbf" // U+FEFF

// Name returns the file name.
func (f *File) Name() string { return f.name }

// Base returns the position of the file's first byte.
func (f *File) Base() Pos { return Pos(f.base) }

// Size returns the file size in bytes.
func (f *File) Size() int { return len(f.src) }

// Src returns the file's contents.
func (f *File) Src() []byte { return f.src }

// LineCount returns the number of lines.
func (f *File) LineCount() int { return len(f.lines) }

// Pos returns the position of a byte offset, 0 ≤ offset ≤ Size().
func (f *File) Pos(offset int) Pos {
	if offset < 0 || offset > len(f.src) {
		panic(fmt.Sprintf("syntax: offset %d out of range [0, %d]", offset, len(f.src)))
	}
	return Pos(f.base + offset)
}

// Offset returns the byte offset of a position in f.
func (f *File) Offset(p Pos) int {
	off := int(p) - f.base
	if off < 0 || off > len(f.src) {
		panic(fmt.Sprintf("syntax: position %d not in file %s", p, f.name))
	}
	return off
}

// Position decodes a position in f.
func (f *File) Position(p Pos) Position {
	off := f.Offset(p)
	i := sort.Search(len(f.lines), func(i int) bool { return f.lines[i] > off }) - 1
	start := f.lines[i]
	if start == 0 && len(f.src) >= len(bom) && string(f.src[:len(bom)]) == bom && off >= len(bom) {
		start = len(bom) // a leading BOM is ignored
	}
	return Position{
		Filename: f.name,
		Offset:   off,
		Line:     i + 1,
		Column:   utf8.RuneCount(f.src[start:off]) + 1,
	}
}

// Line returns the text of line n (from 1), without its line ending and
// without a leading BOM, for source excerpts.
func (f *File) Line(n int) []byte {
	if n < 1 || n > len(f.lines) {
		return nil
	}
	start, end := f.lines[n-1], len(f.src)
	if n < len(f.lines) {
		end = f.lines[n] - 1
	}
	line := f.src[start:end]
	if n == 1 && len(line) >= len(bom) && string(line[:len(bom)]) == bom {
		line = line[len(bom):]
	}
	if len(line) > 0 && line[len(line)-1] == '\r' {
		line = line[:len(line)-1]
	}
	return line
}

// A FileSet holds source files, and maps positions to them.
type FileSet struct {
	base  int
	files []*File
}

// NewFileSet returns an empty file set.
func NewFileSet() *FileSet { return &FileSet{base: 1} }

// Clone returns a copy of the file set, to which files can be added
// without changing s.
func (s *FileSet) Clone() *FileSet {
	return &FileSet{base: s.base, files: slices.Clone(s.files)}
}

// AddFile adds a file with the given contents. Each file occupies Size()+1
// positions, so the end of file has a position too.
func (s *FileSet) AddFile(name string, src []byte) *File {
	f := &File{name: name, base: s.base, src: src, lines: []int{0}}
	for i, b := range src {
		if b == '\n' {
			f.lines = append(f.lines, i+1)
		}
	}
	s.base += len(src) + 1
	s.files = append(s.files, f)
	return f
}

// File returns the file containing p, or nil.
func (s *FileSet) File(p Pos) *File {
	if !p.IsValid() {
		return nil
	}
	i := sort.Search(len(s.files), func(i int) bool { return s.files[i].base > int(p) }) - 1
	if i < 0 {
		return nil
	}
	f := s.files[i]
	if int(p) > f.base+len(f.src) {
		return nil
	}
	return f
}

// Position decodes p. It returns the zero Position for an unknown p.
func (s *FileSet) Position(p Pos) Position {
	if f := s.File(p); f != nil {
		return f.Position(p)
	}
	return Position{}
}
