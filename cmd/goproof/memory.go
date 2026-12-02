package main

import (
	"fmt"
	"os"
	"runtime/debug"
	"runtime/metrics"
	"strconv"
	"strings"
)

// defaultMaxMem is the memory limit without -maxmem or GOMEMLIMIT.
const defaultMaxMem = 4 << 30

// memSize is a size in bytes, given as a number with an optional suffix
// KiB, MiB, or GiB.
type memSize int64

func (m *memSize) String() string { return formatSize(int64(*m)) }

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

// formatSize prints n in the largest unit that divides it.
func formatSize(n int64) string {
	for i, suf := range []string{"GiB", "MiB", "KiB"} {
		if u := int64(1) << (10 * (3 - i)); n%u == 0 {
			return strconv.FormatInt(n/u, 10) + suf
		}
	}
	return strconv.FormatInt(n, 10)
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

// memGuard fails once the heap exceeds its limit, and keeps failing
// until reset: what the check does after may follow from it.
type memGuard struct {
	limit   int64
	peak    int64 // the largest live heap seen since reset
	err     error
	samples []metrics.Sample
}

func newMemGuard(limit int64) *memGuard {
	return &memGuard{limit: limit, samples: []metrics.Sample{{Name: "/gc/heap/live:bytes"}}}
}

// check is the interrupt given to the kernel and the elaborator.
func (g *memGuard) check() error {
	if g.err != nil {
		return g.err
	}
	// The live heap of the last collection: the soft limit makes the
	// collector run more often as it nears the limit.
	h := g.heap()
	g.peak = max(g.peak, h)
	if h > g.limit/10*9 {
		g.err = fmt.Errorf("memory limit exceeded (%s)", formatSize(g.limit))
	}
	return g.err
}

func (g *memGuard) heap() int64 {
	metrics.Read(g.samples)
	if v := g.samples[0].Value; v.Kind() == metrics.KindUint64 {
		return int64(v.Uint64())
	}
	return 0
}

// reset clears a failure and the peak, for the next package.
func (g *memGuard) reset() { g.err, g.peak = nil, g.heap() }
