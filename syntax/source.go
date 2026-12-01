package syntax

import (
	"os"
	"unicode/utf8"
)

// An Error is a lexical or syntax error.
type Error struct {
	Pos Pos
	Msg string
}

func (e *Error) Error() string { return e.Msg }

// ReadFile reads a source file into the file set.
func ReadFile(fset *FileSet, filename string) (*File, error) {
	src, err := os.ReadFile(filename)
	if err != nil {
		return nil, err
	}
	return fset.AddFile(filename, src), nil
}

// CheckEncoding reports invalid UTF-8, and byte order marks other than one
// at the start of the file (spec §3).
func CheckEncoding(f *File) []*Error {
	var errs []*Error
	src := f.src
	for off := 0; off < len(src); {
		r, n := utf8.DecodeRune(src[off:])
		switch {
		case r == utf8.RuneError && n == 1:
			errs = append(errs, &Error{f.Pos(off), "invalid UTF-8 encoding"})
		case r == 0xFEFF && off > 0:
			errs = append(errs, &Error{f.Pos(off), "byte order mark not at the start of the file"})
		}
		off += n
	}
	return errs
}
