package limit

import (
	"fmt"
	"os"
	"runtime/debug"
	"strconv"
	"strings"
)

// DefaultMaxMem is the memory limit without a flag or GOMEMLIMIT.
const DefaultMaxMem = 4 << 30

// Size is a size in bytes, as a flag: a number with an optional suffix
// KiB, MiB, or GiB.
type Size int64

func (m *Size) String() string { return FormatSize(int64(*m)) }

func (m *Size) Set(s string) error {
	mult := int64(1)
	for i, suf := range []string{"KiB", "MiB", "GiB"} {
		if t, ok := strings.CutSuffix(s, suf); ok {
			s, mult = t, 1<<(10*(i+1))
			break
		}
	}
	n, err := strconv.ParseInt(s, 10, 64)
	if err != nil || n <= 0 || n > (1<<62)/mult {
		return fmt.Errorf("bad size %q: want bytes, or a number with KiB, MiB, or GiB", s)
	}
	*m = Size(n * mult)
	return nil
}

// DefaultSize is GOMEMLIMIT if set, else DefaultMaxMem.
func DefaultSize() Size {
	if os.Getenv("GOMEMLIMIT") != "" {
		if l := debug.SetMemoryLimit(-1); l > 0 && l < 1<<62 {
			return Size(l)
		}
	}
	return DefaultMaxMem
}
