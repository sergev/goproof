// Package diag reports errors, warnings, and notes in the style of GCC, as
// specified in doc/Language_Specification.md, Appendix B.
package diag

import (
	"cmp"
	"fmt"
	"io"
	"slices"
	"strings"
	"unicode/utf8"

	"goproof/syntax"
)

// Severity is the kind of a diagnostic.
type Severity int

const (
	Error Severity = iota
	Warning
	Note
)

func (s Severity) String() string {
	switch s {
	case Error:
		return "error"
	case Warning:
		return "warning"
	}
	return "note"
}

// A Diagnostic is an error or warning, with notes.
type Diagnostic struct {
	Pos      syntax.Pos
	Severity Severity
	Msg      string
	Notes    []*Diagnostic
}

// Notef adds a note to d and returns d.
func (d *Diagnostic) Notef(pos syntax.Pos, format string, args ...any) *Diagnostic {
	d.Notes = append(d.Notes, &Diagnostic{Pos: pos, Severity: Note, Msg: fmt.Sprintf(format, args...)})
	return d
}

// A List collects the diagnostics of a run.
type List struct {
	fset  *syntax.FileSet
	diags []*Diagnostic
}

// NewList returns an empty list for positions in fset.
func NewList(fset *syntax.FileSet) *List { return &List{fset: fset} }

// Errorf adds an error.
func (l *List) Errorf(pos syntax.Pos, format string, args ...any) *Diagnostic {
	return l.add(pos, Error, fmt.Sprintf(format, args...))
}

// Warningf adds a warning.
func (l *List) Warningf(pos syntax.Pos, format string, args ...any) *Diagnostic {
	return l.add(pos, Warning, fmt.Sprintf(format, args...))
}

// Notef adds a note of its own, as trace reports the proof state.
func (l *List) Notef(pos syntax.Pos, format string, args ...any) *Diagnostic {
	return l.add(pos, Note, fmt.Sprintf(format, args...))
}

func (l *List) add(pos syntax.Pos, sev Severity, msg string) *Diagnostic {
	d := &Diagnostic{Pos: pos, Severity: sev, Msg: msg}
	l.diags = append(l.diags, d)
	return d
}

// AddSyntax adds lexical or syntax errors and warnings.
func (l *List) AddSyntax(errs []*syntax.Error) {
	for _, e := range errs {
		if e.Warning {
			l.add(e.Pos, Warning, e.Msg)
		} else {
			l.add(e.Pos, Error, e.Msg)
		}
	}
}

// Len returns the number of diagnostics added so far.
func (l *List) Len() int { return len(l.diags) }

// Truncate drops the diagnostics added after the first n, to retract
// those of an attempt that failed. Diagnostics must not have been called
// in between: it sorts them.
func (l *List) Truncate(n int) { l.diags = l.diags[:n] }

// Since returns the diagnostics added after the first n, in the order
// added. Diagnostics must not have been called in between.
func (l *List) Since(n int) []*Diagnostic { return l.diags[n:] }

// Diagnostics returns the diagnostics in source order.
func (l *List) Diagnostics() []*Diagnostic {
	l.sort()
	return l.diags
}

// Count returns the number of diagnostics of a severity.
func (l *List) Count(sev Severity) int {
	n := 0
	for _, d := range l.diags {
		if d.Severity == sev {
			n++
		}
	}
	return n
}

// ErrorCount returns the number of errors.
func (l *List) ErrorCount() int { return l.Count(Error) }

// sort orders diagnostics by file name, then offset. Diagnostics without
// a position come first. The order is stable otherwise.
func (l *List) sort() {
	slices.SortStableFunc(l.diags, func(a, b *Diagnostic) int {
		pa, pb := l.fset.Position(a.Pos), l.fset.Position(b.Pos)
		if pa.IsValid() != pb.IsValid() {
			if pa.IsValid() {
				return 1
			}
			return -1
		}
		if c := cmp.Compare(pa.Filename, pb.Filename); c != 0 {
			return c
		}
		return cmp.Compare(pa.Offset, pb.Offset)
	})
}

// GCC's default colors.
const (
	colorLocus   = "\x1b[01m"
	colorError   = "\x1b[01;31m"
	colorWarning = "\x1b[01;35m"
	colorNote    = "\x1b[01;36m"
	colorCaret   = "\x1b[01;32m"
	colorReset   = "\x1b[m"
)

// Print writes the diagnostics in source order.
func (l *List) Print(w io.Writer, color bool) error {
	var b strings.Builder
	for _, d := range l.Diagnostics() {
		l.format(&b, d, color, true)
		for _, n := range d.Notes {
			l.format(&b, n, color, false)
		}
	}
	_, err := io.WriteString(w, b.String())
	return err
}

func (l *List) format(b *strings.Builder, d *Diagnostic, color, excerpt bool) {
	paint := func(c, s string) string {
		if color {
			return c + s + colorReset
		}
		return s
	}
	p := l.fset.Position(d.Pos)
	if p.IsValid() {
		b.WriteString(paint(colorLocus, p.String()+":"))
		b.WriteByte(' ')
	}
	sc := map[Severity]string{Error: colorError, Warning: colorWarning, Note: colorNote}[d.Severity]
	fmt.Fprintf(b, "%s %s\n", paint(sc, d.Severity.String()+":"), d.Msg)
	if !excerpt || !p.IsValid() {
		return
	}
	line := l.fset.File(d.Pos).Line(p.Line)
	fmt.Fprintf(b, "%5d | %s\n", p.Line, line)
	// Keep tabs, so the caret lines up with the source.
	var pad strings.Builder
	for i, n := 0, 0; i < len(line) && n < p.Column-1; n++ {
		r, size := utf8.DecodeRune(line[i:])
		if r == '\t' {
			pad.WriteByte('\t')
		} else {
			pad.WriteByte(' ')
		}
		i += size
	}
	fmt.Fprintf(b, "%5s | %s%s\n", "", pad.String(), paint(colorCaret, "^"))
}
