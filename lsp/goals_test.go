package lsp

import (
	"encoding/json"
	"fmt"
	"io"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"goproof/limit"
	"goproof/syntax"
)

// goalsAt asks for the goals at the position of the first occurrence of
// marker in text, plus delta bytes.
func (c *client) goalsAt(uri, text, marker string, delta int) *goalsResult {
	c.t.Helper()
	i := strings.Index(text, marker)
	if i < 0 {
		c.t.Fatalf("no %q", marker)
	}
	return c.goalsAtOffset(uri, text, i+delta)
}

// goalsAtOffset asks for the goals at an offset of text.
func (c *client) goalsAtOffset(uri, text string, off int) *goalsResult {
	c.t.Helper()
	pos := textDocument(text).Position(off, encUTF16)
	m := c.request("goproof/goals", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos})
	if m.Error != nil {
		c.t.Fatalf("goals: %v", m.Error)
	}
	if string(m.Result) == "null" {
		return nil
	}
	var r goalsResult
	if err := json.Unmarshal(m.Result, &r); err != nil {
		c.t.Fatal(err)
	}
	return &r
}

func TestGoals(t *testing.T) {
	text := `package p

theorem A(p, q Prop, hp p, hq q) p && q {
	constructor
	exact hp

	exact hq
}

theorem B(n Nat) n + 0 == n { omega }

theorem C(p Prop, hp p) p {
	exact nope
}

theorem D(p Prop, hp p) p {
	cases 1 {
	case Zero:
	case Succ(k): exact hp
	}
}
`
	root := writeModule(t, map[string]string{"goproof.mod": "module example.com/t\n"})
	c := newClient(t, Options{})
	c.initialize()
	uri := c.open(filepath.Join(root, "p", "p.gp"), text)
	c.diagnostics(uri) // the first check, which may take longer than goals wait
	last := func(gs []string) string {
		if len(gs) == 0 {
			return "none"
		}
		g := gs[len(gs)-1]
		return g[strings.LastIndex(g, "\n")+1:]
	}
	// Inside a tactic: its goals before and after.
	r := c.goalsAt(uri, text, "constructor", 3)
	if r == nil || len(r.Before) != 1 || last(r.Before) != "|- p && q" || len(r.After) != 2 || last(r.After) != "|- q" {
		t.Fatalf("in constructor: %+v", r)
	}
	if r.Range.Start != (Position{3, 1}) || r.Range.End != (Position{3, 12}) {
		t.Errorf("range of constructor: %+v", r.Range)
	}
	if !strings.Contains(r.Before[0], "hp p\n") {
		t.Errorf("hypotheses: %q", r.Before[0])
	}
	// Between two tactics: the state after the one before.
	r = c.goalsAt(uri, text, "exact hp\n\n", len("exact hp\n"))
	if r == nil || len(r.After) != 1 || last(r.After) != "|- q" || r.Range.Start.Line != 4 {
		t.Errorf("between tactics: %+v", r)
	}
	// At the start of the block: the block's goals.
	r = c.goalsAt(uri, text, "p && q {\n", len("p && q {"))
	if r == nil || len(r.Before) != 1 || last(r.Before) != "|- p && q" {
		t.Errorf("at the start of the block: %+v", r)
	}
	// At the end of a tactic.
	r = c.goalsAt(uri, text, "omega", 5)
	if r == nil || last(r.Before) != "|- n + 0 == n" || len(r.After) != 0 {
		t.Errorf("after omega: %+v", r)
	}
	// A tactic that failed: its goals before it.
	r = c.goalsAt(uri, text, "exact nope", 2)
	if r == nil || !r.Failed || last(r.Before) != "|- p" {
		t.Errorf("in a failed tactic: %+v", r)
	}
	// In an empty case clause: the goal of the case.
	r = c.goalsAt(uri, text, "case Zero:", len("case Zero:"))
	if r == nil || last(r.Before) != "|- p" || len(r.After) != 1 {
		t.Errorf("in an empty case: %+v", r)
	}
	// Outside proofs.
	for _, marker := range []string{"package", "theorem B"} {
		if r := c.goalsAt(uri, text, marker, 1); r != nil {
			t.Errorf("at %s: %+v", marker, r)
		}
	}
	// Right after an edit, the goals are those of the new text: the
	// request waits for the check.
	edited := strings.Replace(text, "omega", "rfl", 1)
	c.change(uri, 2, edited)
	r = c.goalsAt(uri, edited, "rfl", 1)
	if r == nil || last(r.Before) != "|- n + 0 == n" || r.Range.End.Character-r.Range.Start.Character != 3 {
		t.Errorf("after an edit: %+v", r)
	}
	c.request("shutdown", nil)
	c.exit()
}

func TestMapOffset(t *testing.T) {
	old := "abc def ghi"
	for _, tt := range []struct {
		text string
		off  int
		want int
	}{
		{"abc def ghi", 5, 5},
		{"abc dXXef ghi", 2, 2},  // before the change
		{"abc dXXef ghi", 11, 9}, // after it
		{"abc dXXef ghi", 6, 5},  // in it: its start
		{"abc ghi", 5, 9},        // after a deletion
	} {
		if got := mapOffset(tt.text, old, tt.off); got != tt.want {
			t.Errorf("mapOffset(%q, %d) = %d, want %d", tt.text, tt.off, got, tt.want)
		}
	}
}

// TestGoalsEverywhere checks examples/ and examples/exercises/: every
// tactic that ran has goals, and the goals request answers at every
// position inside a proof.
func TestGoalsEverywhere(t *testing.T) {
	for _, dir := range []string{"../examples", "../examples/exercises"} {
		t.Run(filepath.Base(dir), func(t *testing.T) {
			names, _ := filepath.Glob(filepath.Join(dir, "*.gp"))
			s := NewServer(strings.NewReader(""), io.Discard, Options{})
			w := makeWorkspace(s)
			path, _ := filepath.Abs(names[0])
			if !w.check(path, nil, limit.New(0)) || w.result.pkg == nil {
				t.Fatal("not checked")
			}
			if n := w.result.diags.ErrorCount(); n > 0 {
				t.Fatalf("%d errors:\n%s", n, describeDiags(w))
			}
			total := 0
			defer func() {
				if total < 100 {
					t.Errorf("only %d tactics", total)
				}
			}()
			for _, name := range names {
				abs, _ := filepath.Abs(name)
				snap := w.snaps[abs]
				if snap == nil {
					t.Errorf("%s: no snapshot", name)
					continue
				}
				fset := syntax.NewFileSet()
				f, _ := syntax.ParseFile(fset, abs, []byte(snap.text))
				file := fset.File(f.Pos())
				var missing []string
				seen := 0
				syntax.Inspect(f, func(n syntax.Node) bool {
					switch n := n.(type) {
					case *syntax.Try, *syntax.For:
						return false // may not run
					case syntax.Tactic:
						seen++
						from, to := file.Offset(n.Pos()), file.Offset(n.End())
						if !slices.ContainsFunc(snap.tactics, func(ts tacticSpan) bool { return ts.from == from && ts.to == to }) {
							missing = append(missing, fmt.Sprintf("%s:%d", filepath.Base(name), textDocument(snap.text).Position(from, encUTF8).Line+1))
						}
					}
					return true
				})
				if len(missing) > 0 {
					t.Errorf("tactics without goals: %s", strings.Join(missing, ", "))
				}
				total += seen
				// Every position inside a proof block has goals.
				for _, ts := range snap.tactics {
					for off := ts.from; off <= ts.to; off++ {
						if snap.goalsAt(off) == nil {
							t.Fatalf("%s: no goals at offset %d", name, off)
						}
					}
				}
			}
		})
	}
}
