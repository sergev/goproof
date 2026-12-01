package diag

import (
	"fmt"
	"os"
)

// ColorMode selects when to colorize diagnostics. It is a flag.Value for
// the option -color=auto|always|never.
type ColorMode int

const (
	ColorAuto ColorMode = iota
	ColorAlways
	ColorNever
)

func (m ColorMode) String() string {
	return [...]string{"auto", "always", "never"}[m]
}

// Set parses a mode.
func (m *ColorMode) Set(s string) error {
	switch s {
	case "auto":
		*m = ColorAuto
	case "always":
		*m = ColorAlways
	case "never":
		*m = ColorNever
	default:
		return fmt.Errorf("invalid color mode %q: want auto, always, or never", s)
	}
	return nil
}

// UseColor reports whether to colorize output to f. In auto mode, it does
// when f is a terminal, NO_COLOR is empty, and TERM is not "dumb".
func UseColor(m ColorMode, f *os.File) bool {
	switch m {
	case ColorAlways:
		return true
	case ColorNever:
		return false
	}
	if os.Getenv("NO_COLOR") != "" || os.Getenv("TERM") == "dumb" {
		return false
	}
	return isTerminal(f)
}

// isTerminal approximates isatty with the standard library: a terminal is a
// character device.
func isTerminal(f *os.File) bool {
	fi, err := f.Stat()
	return err == nil && fi.Mode()&os.ModeCharDevice != 0
}
