package limit

import (
	"runtime"
	"strings"
	"testing"
	"time"
)

func TestGuard(t *testing.T) {
	g := New(0)
	if err := g.Check(); err != nil {
		t.Fatalf("no limits: %v", err)
	}
	g.Timeout = 10 * time.Millisecond
	g.Begin()
	time.Sleep(20 * time.Millisecond)
	if err := g.Check(); err == nil || !strings.Contains(err.Error(), "time limit exceeded") {
		t.Errorf("after the time limit: %v", err)
	}
	g.Reset()
	if err := g.Check(); err != nil {
		t.Errorf("after reset: %v", err)
	}
	g.Begin()
	if err := g.Check(); err != nil {
		t.Errorf("a new declaration: %v", err)
	}
	g.Cancel()
	if err := g.Check(); err != ErrCanceled {
		t.Errorf("after cancel: %v", err)
	}
	g.Reset()
	if err := g.Check(); err != ErrCanceled || g.Err() != ErrCanceled {
		t.Errorf("a cancellation stays after reset: %v", err)
	}
	runtime.GC() // the live heap is that of the last collection
	m := New(1)  // a heap of one byte is over any limit
	if err := m.Check(); err == nil || !strings.Contains(err.Error(), "memory limit exceeded (1)") {
		t.Errorf("memory: %v", err)
	}
	if FormatSize(3<<30) != "3GiB" || FormatSize(1536) != "1536" || FormatSize(2048) != "2KiB" {
		t.Errorf("FormatSize: %s %s", FormatSize(3<<30), FormatSize(1536))
	}
}
