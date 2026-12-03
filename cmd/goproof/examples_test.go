package main

import (
	"io"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/syntax"
)

// TestExamples checks examples/ as one package: no errors, and no
// warnings but for the uses of sorry it demonstrates.
func TestExamples(t *testing.T) {
	checkClean(t, "../../examples", true)
}

// TestExercises checks the textbook exercises, one package: no errors
// and no warnings.
func TestExercises(t *testing.T) {
	checkClean(t, "../../examples/exercises", false)
}

// TestTPiL checks the ports of Theorem Proving in Lean 4, one package
// per chapter: no errors and no warnings.
func TestTPiL(t *testing.T) {
	checkClean(t, "../../examples/tpil/...", false)
}

// TestEuclid checks the propositions of Euclid's Elements in System E:
// no errors and no warnings.
func TestEuclid(t *testing.T) {
	checkClean(t, "../../examples/euclid/...", false)
}

// checkClean checks path and reports its diagnostics; sorry warnings
// are allowed if allowSorry.
func checkClean(t *testing.T, path string, allowSorry bool) {
	t.Helper()
	fset := syntax.NewFileSet()
	list := diag.NewList(fset)
	if err := checkPaths(fset, []string{path}, checkOptions{}, io.Discard, list); err != nil {
		t.Fatal(err)
	}
	for _, d := range list.Diagnostics() {
		if allowSorry && d.Severity == diag.Warning && strings.Contains(d.Msg, "sorry") {
			continue
		}
		t.Errorf("%s: %s", fset.Position(d.Pos), d.Msg)
	}
}

// TestStress checks the benchmarks' stress package: no errors and no
// warnings.
func TestStress(t *testing.T) {
	checkClean(t, "testdata/stress", false)
}
