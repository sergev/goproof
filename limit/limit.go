// Package limit stops checks that exceed their resources: the memory
// limit of goproof check and goproof lsp, the time limit of a declaration,
// and cancellation by the language server. Its Guard's Check is the
// interrupt given to the kernel and the elaborator.
package limit

import (
	"errors"
	"fmt"
	"runtime/metrics"
	"sync/atomic"
	"time"
)

// ErrCanceled is the failure of a check that was canceled.
var ErrCanceled = errors.New("check canceled")

// Guard fails once the heap exceeds its limit, a declaration its time,
// or the check is canceled, and keeps failing until reset: what the check
// does after may follow from it.
type Guard struct {
	MaxMem  int64         // 0 for no memory limit
	Timeout time.Duration // 0 for no time limit

	Peak     int64 // the largest live heap seen since reset
	err      error
	start    time.Time // of the declaration running
	canceled atomic.Bool
	samples  []metrics.Sample
}

// New returns a guard with a memory limit, and no time limit.
func New(maxMem int64) *Guard {
	return &Guard{MaxMem: maxMem}
}

// Check is the interrupt given to the kernel and the elaborator.
func (g *Guard) Check() error {
	if g.err != nil {
		return g.err
	}
	if g.canceled.Load() {
		g.err = ErrCanceled
		return g.err
	}
	if g.Timeout > 0 && !g.start.IsZero() && time.Since(g.start) > g.Timeout {
		g.err = fmt.Errorf("time limit exceeded (%v)", g.Timeout)
		return g.err
	}
	if g.MaxMem > 0 {
		// The live heap of the last collection: the soft limit makes the
		// collector run more often as it nears the limit.
		h := g.Heap()
		g.Peak = max(g.Peak, h)
		if h > g.MaxMem/10*9 {
			g.err = fmt.Errorf("memory limit exceeded (%s)", FormatSize(g.MaxMem))
		}
	}
	return g.err
}

// Err returns the failure, or nil.
func (g *Guard) Err() error { return g.err }

// Begin starts the clock of a declaration or directive.
func (g *Guard) Begin() { g.start = time.Now() }

// Cancel makes the check fail at its next interrupt. It may be called
// from another goroutine.
func (g *Guard) Cancel() { g.canceled.Store(true) }

// Heap returns the live heap of the last collection.
func (g *Guard) Heap() int64 {
	if g.samples == nil {
		g.samples = []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
	}
	metrics.Read(g.samples)
	if v := g.samples[0].Value; v.Kind() == metrics.KindUint64 {
		return int64(v.Uint64())
	}
	return 0
}

// Reset clears a failure and the peak, for the next package. A
// cancellation stays.
func (g *Guard) Reset() { g.err, g.Peak, g.start = nil, g.Heap(), time.Time{} }

// FormatSize prints n in the largest unit that divides it.
func FormatSize(n int64) string {
	for i, suf := range []string{"GiB", "MiB", "KiB"} {
		if u := int64(1) << (10 * (3 - i)); n%u == 0 {
			return fmt.Sprintf("%d%s", n/u, suf)
		}
	}
	return fmt.Sprint(n)
}
