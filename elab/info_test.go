package elab

import (
	"fmt"
	"os"
	"slices"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/syntax"
)

// TestInfo checks the goals recorded at each tactic of testdata/tactics.gp
// against the golden file testdata/tactics.info.
func TestInfo(t *testing.T) {
	const path = "testdata/tactics.gp"
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	fset, env, prelude := sharedPrelude(t)
	f, errs := syntax.ParseFile(fset, path, src)
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	diags := diag.NewList(fset)
	info := &Info{}
	Check(fset, []*syntax.SourceFile{f}, env, &Config{Universe: prelude, Info: info}, diags)
	if diags.ErrorCount() > 0 {
		t.Fatalf("errors in %s", path)
	}
	got := formatInfo(fset, info)
	golden := "testdata/tactics.info"
	if *update {
		if err := os.WriteFile(golden, []byte(got), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(golden)
	if err != nil {
		t.Fatal(err)
	}
	if got != string(want) {
		t.Errorf("goals differ from %s; run go test -update and inspect the diff", golden)
	}
	// Every tactic has its goals: no tactic of the file is missing.
	var missing []string
	for _, d := range f.Decls {
		td, ok := d.(*syntax.TheoremDecl)
		if !ok || td.Body == nil {
			continue
		}
		for _, tac := range td.Body.Tactics {
			if !slices.ContainsFunc(info.Tactics, func(ti TacticInfo) bool { return ti.From == tac.Pos() && ti.To == tac.End() }) {
				missing = append(missing, fset.Position(tac.Pos()).String())
			}
		}
	}
	if len(missing) > 0 {
		t.Errorf("tactics without goals: %s", strings.Join(missing, ", "))
	}
}

// formatInfo prints the tactics recorded, in source order, with their goals.
func formatInfo(fset *syntax.FileSet, info *Info) string {
	ts := slices.Clone(info.Tactics)
	slices.SortStableFunc(ts, func(a, b TacticInfo) int {
		if a.From != b.From {
			return int(a.From - b.From)
		}
		return int(b.To - a.To)
	})
	var b strings.Builder
	goals := func(label string, gs []string) {
		if len(gs) == 0 {
			fmt.Fprintf(&b, "  %s: no goals\n", label)
			return
		}
		fmt.Fprintf(&b, "  %s:\n", label)
		for _, g := range gs {
			for _, line := range strings.Split(g, "\n") {
				fmt.Fprintf(&b, "    %s\n", line)
			}
		}
	}
	for _, ti := range ts {
		from, to := fset.Position(ti.From), fset.Position(ti.To)
		fmt.Fprintf(&b, "%d:%d-%d:%d\n", from.Line, from.Column, to.Line, to.Column)
		goals("before", ti.Before)
		if ti.Failed {
			b.WriteString("  failed\n")
		} else {
			goals("after", ti.After)
		}
	}
	return b.String()
}
