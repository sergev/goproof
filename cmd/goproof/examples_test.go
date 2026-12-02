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
	fset := syntax.NewFileSet()
	list := diag.NewList(fset)
	if err := checkPaths(fset, []string{"../../examples"}, "", io.Discard, list); err != nil {
		t.Fatal(err)
	}
	for _, d := range list.Diagnostics() {
		if d.Severity == diag.Warning && strings.Contains(d.Msg, "sorry") {
			continue
		}
		t.Errorf("%s: %s", fset.Position(d.Pos), d.Msg)
	}
}
