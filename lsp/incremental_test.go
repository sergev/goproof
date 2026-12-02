package lsp

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"strings"
	"testing"
	"time"

	"goproof/kernel"
	"goproof/limit"
)

// edits returns versions of src, each an edit of the one before or of
// src: blank lines, a comment in a proof, a tactic broken and fixed, a
// changed statement, and a declaration added and removed.
func edits(t *testing.T, src string) []string {
	t.Helper()
	decl := regexp.MustCompile(`(?m)^(theorem|func) `)
	starts := decl.FindAllStringIndex(src, -1)
	if len(starts) < 3 {
		t.Fatalf("too few declarations")
	}
	last := starts[len(starts)-1][0]
	// A theorem in the middle, with a body that is a tactic block.
	var mid, body int
	thm := regexp.MustCompile(`^theorem (\([^)]*\) )?\w+(\[[^\]]*\])?\(`)
	for _, s := range starts[len(starts)/3:] {
		line := src[s[0]:]
		line = line[:strings.IndexByte(line, '\n')+1]
		if thm.MatchString(line) && strings.HasSuffix(line, "{\n") {
			mid, body = s[0], s[0]+len(line)
			break
		}
	}
	if body == 0 {
		t.Fatalf("no theorem with a tactic block in the middle")
	}
	params := mid + len(thm.FindString(src[mid:]))
	hyp := "hExtra True, "
	if src[params] == ')' {
		hyp = "hExtra True"
	}
	first := starts[0][0]
	ins := func(s string, at int, x string) string { return s[:at] + x + s[at:] }
	commented := ins(src, body, "\t// edited\n")
	return []string{
		ins(src, last, "\n"),    // nothing changes but positions
		ins(src, first, "\n\n"), // all positions move
		commented,               // a proof's text changes
		ins(commented, body, "\texact noSuchLemma\n"), // and fails
		commented,             // and is fixed
		ins(src, params, hyp), // a statement changes
		ins(src, first, "theorem aaaNew() 1 == 1 { rfl }\n\n"),
		src,
	}
}

// TestIncremental checks packages after each of a sequence of edits, from
// the check before, and compares the result with a fresh check: the
// diagnostics, the records, and the view must be the same.
func TestIncremental(t *testing.T) {
	files := []string{
		"../examples/exercises/lists.gp",
		"../std/list/perm.gp",
		"../std/order/order.gp",
		"../std/nat/dvd.gp",
	}
	if testing.Short() {
		files = files[:1]
	}
	for _, name := range files {
		t.Run(filepath.Base(filepath.Dir(name))+"/"+filepath.Base(name), func(t *testing.T) {
			t.Parallel()
			path, _ := filepath.Abs(name)
			src, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			s := NewServer(strings.NewReader(""), io.Discard, Options{})
			inc, fresh := makeWorkspace(s), makeWorkspace(s)
			guard := limit.New(0)
			check := func(w *workspace, text string) {
				t.Helper()
				if !w.check(path, map[string][]byte{path: []byte(text)}, guard) {
					t.Fatal("canceled")
				}
				if w.result.pkg == nil {
					t.Fatalf("not elaborated:\n%s", describeDiags(w))
				}
			}
			check(inc, string(src))
			n := len(inc.env.Records()) - inc.result.start
			for i, v := range edits(t, string(src)) {
				check(inc, v)
				fresh.last = "" // no previous check
				check(fresh, v)
				if a, b := describeDiags(inc), describeDiags(fresh); a != b {
					t.Errorf("edit %d: diagnostics differ:\nincremental:\n%s\nfresh:\n%s", i, a, b)
				}
				ra, rb := inc.env.Records()[inc.result.start:], fresh.env.Records()[fresh.result.start:]
				if len(ra) != len(rb) {
					t.Errorf("edit %d: %d records, fresh %d", i, len(ra), len(rb))
				} else {
					for j := range ra {
						if !sameRecord(ra[j], rb[j]) {
							t.Errorf("edit %d: record %d differs: %s, fresh %s", i, j, ra[j].Name, rb[j].Name)
							break
						}
					}
				}
				if !reflect.DeepEqual(inc.result.pkg.View(), fresh.result.pkg.View()) {
					t.Errorf("edit %d: views differ", i)
				}
				ia, ib := inc.result.pkg.Info, fresh.result.pkg.Info
				if len(ia.Tactics) != len(ib.Tactics) || len(ia.Terms) != len(ib.Terms) {
					t.Errorf("edit %d: %d tactics and %d terms recorded, fresh %d and %d", i, len(ia.Tactics), len(ia.Terms), len(ib.Tactics), len(ib.Terms))
				}
				if i <= 1 && inc.result.pkg.Readded != n {
					t.Errorf("edit %d: %d of %d records put back", i, inc.result.pkg.Readded, n)
				}
			}
		})
	}
}

func describeDiags(w *workspace) string {
	var b strings.Builder
	for _, d := range w.result.diags.Diagnostics() {
		fmt.Fprintf(&b, "%s: %s: %s\n", w.fset.Position(d.Pos), d.Severity, d.Msg)
		for _, n := range d.Notes {
			fmt.Fprintf(&b, "\t%s: %s\n", w.fset.Position(n.Pos), n.Msg)
		}
	}
	return b.String()
}

func sameRecord(a, b kernel.Record) bool {
	eq := func(x, y *kernel.Expr) bool {
		return x == nil && y == nil || x != nil && y != nil && kernel.Equal(x, y)
	}
	if a.Kind != b.Kind || a.Name != b.Name || !reflect.DeepEqual(a.LevelParams, b.LevelParams) || !eq(a.Type, b.Type) || !eq(a.Value, b.Value) || len(a.Types) != len(b.Types) {
		return false
	}
	for i := range a.Types {
		if a.Types[i].Name != b.Types[i].Name || !eq(a.Types[i].Type, b.Types[i].Type) {
			return false
		}
	}
	return true
}

// TestIncrementalAfterCancel cancels checks part of the way, then checks
// from what they left: the result must still be that of a fresh check.
func TestIncrementalAfterCancel(t *testing.T) {
	path, _ := filepath.Abs("../std/nat/dvd.gp")
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	vs := edits(t, string(src))
	s := NewServer(strings.NewReader(""), io.Discard, Options{})
	inc, fresh := makeWorkspace(s), makeWorkspace(s)
	inc.check(path, map[string][]byte{path: src}, limit.New(0))
	for i, delay := range []time.Duration{time.Millisecond, 20 * time.Millisecond, 100 * time.Millisecond, 400 * time.Millisecond} {
		// Checks of two edits, each canceled after delay.
		for k := range 2 {
			g := limit.New(0)
			timer := time.AfterFunc(delay, g.Cancel)
			inc.check(path, map[string][]byte{path: []byte(vs[(2*i+k+3)%len(vs)])}, g)
			timer.Stop()
		}
		// Then the next edit, to the end.
		v := vs[(2*i+1)%len(vs)]
		if !inc.check(path, map[string][]byte{path: []byte(v)}, limit.New(0)) {
			t.Fatal("canceled")
		}
		fresh.last = ""
		fresh.check(path, map[string][]byte{path: []byte(v)}, limit.New(0))
		if a, b := describeDiags(inc), describeDiags(fresh); a != b {
			t.Errorf("after a cancel at %v: diagnostics differ:\nincremental:\n%s\nfresh:\n%s", delay, a, b)
		}
		ra, rb := inc.env.Records()[inc.result.start:], fresh.env.Records()[fresh.result.start:]
		same := len(ra) == len(rb)
		for j := 0; same && j < len(ra); j++ {
			same = sameRecord(ra[j], rb[j])
		}
		if !same {
			t.Errorf("after a cancel at %v: records differ", delay)
		}
	}
}

// TestFreshStart checks that a session whose file set grows past its
// bound starts afresh, and still checks as before.
func TestFreshStart(t *testing.T) {
	defer func(n int) { maxParsed = n }(maxParsed)
	maxParsed = 1 << 10
	path, _ := filepath.Abs("../std/order/order.gp")
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	s := NewServer(strings.NewReader(""), io.Discard, Options{})
	w := makeWorkspace(s)
	for i := range 3 {
		text := string(src) + strings.Repeat("\n", i)
		if !w.check(path, map[string][]byte{path: []byte(text)}, limit.New(0)) || w.result.pkg == nil || w.result.diags.Len() != 0 {
			t.Fatalf("check %d: %s", i, describeDiags(w))
		}
	}
	if w.resets != 2 {
		t.Errorf("%d fresh starts, want 2", w.resets)
	}
}
