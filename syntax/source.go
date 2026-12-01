package syntax

import "os"

// An Error is a lexical or syntax error, or a warning.
type Error struct {
	Pos     Pos
	Msg     string
	Warning bool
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
