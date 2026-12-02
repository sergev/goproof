package main

import (
	"fmt"
	"os"
	"runtime/debug"
	"strconv"
	"strings"

	"goproof/limit"
)

// defaultMaxMem is the memory limit without -maxmem or GOMEMLIMIT.
const defaultMaxMem = 4 << 30

// memSize is a size in bytes, given as a number with an optional suffix
// KiB, MiB, or GiB.
type memSize int64

func (m *memSize) String() string { return limit.FormatSize(int64(*m)) }

func (m *memSize) Set(s string) error {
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
	*m = memSize(n * mult)
	return nil
}

// defaultLimit is GOMEMLIMIT if set, else defaultMaxMem.
func defaultLimit() memSize {
	if os.Getenv("GOMEMLIMIT") != "" {
		if l := debug.SetMemoryLimit(-1); l > 0 && l < 1<<62 {
			return memSize(l)
		}
	}
	return defaultMaxMem
}
