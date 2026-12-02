package main

import (
	"goproof/limit"
	"io"
	"runtime"
	"testing"

	"goproof/diag"
	"goproof/syntax"
)

// The cost of a cold check, with no cache: time, allocation, and the
// peak live heap that the memory guard sees (make bench).

func BenchmarkCheckStd(b *testing.B)      { benchCheck(b, "../../std/...") }
func BenchmarkCheckExamples(b *testing.B) { benchCheck(b, "../../examples") }
func BenchmarkCheckStress(b *testing.B)   { benchCheck(b, "testdata/stress") }

func benchCheck(b *testing.B, path string) {
	b.ReportAllocs()
	var peak int64
	for b.Loop() {
		runtime.GC()
		fset := syntax.NewFileSet()
		list := diag.NewList(fset)
		guard := limit.New(defaultMaxMem)
		if err := checkPaths(fset, []string{path}, checkOptions{guard: guard}, io.Discard, list); err != nil {
			b.Fatal(err)
		}
		if list.ErrorCount() > 0 {
			b.Fatalf("%s: %d errors", path, list.ErrorCount())
		}
		peak = max(peak, guard.Peak, guard.Heap())
	}
	b.ReportMetric(float64(peak), "peak-B")
}
