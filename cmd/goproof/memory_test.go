package main

import (
	"runtime"
	"strings"
	"testing"
)

func TestMemSize(t *testing.T) {
	for _, tt := range []struct {
		in   string
		want int64
	}{
		{"1000", 1000},
		{"64KiB", 64 << 10},
		{"512MiB", 512 << 20},
		{"4GiB", 4 << 30},
	} {
		var m memSize
		if err := m.Set(tt.in); err != nil || int64(m) != tt.want {
			t.Errorf("Set(%q) = %d, %v; want %d", tt.in, m, err, tt.want)
		}
		if tt.in != "1000" && m.String() != tt.in {
			t.Errorf("String() = %q, want %q", m.String(), tt.in)
		}
	}
	for _, in := range []string{"", "0", "-1", "1.5GiB", "1GB", "GiB", "99999999999GiB"} {
		var m memSize
		if err := m.Set(in); err == nil {
			t.Errorf("Set(%q) = %d, want an error", in, m)
		}
	}
}

// A check that would exhaust memory stops with an error at the directive,
// and exit status 1.
func TestMaxMem(t *testing.T) {
	runtime.GC()
	file := "../../examples/testdata/errors/memory_eval.gp"
	code, _, stderr := runCmd(t, "", "check", "-cache=false", "-color=never", "-maxmem=128MiB", file)
	if code != 1 || !strings.Contains(stderr, "memory_eval.gp:20:1: error: memory limit exceeded (128MiB)\n") {
		t.Errorf("check -maxmem: exit %d\n%s", code, stderr)
	}
	if code, _, _ := runCmd(t, "", "check", "-maxmem=lots", file); code != 2 {
		t.Errorf("bad -maxmem: exit %d", code)
	}
}
