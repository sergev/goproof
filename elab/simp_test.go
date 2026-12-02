package elab

import (
	"io"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/syntax"
)

// TestSimpSuggest checks that the call simp? suggests proves its goal:
// each simp? of the source is replaced by the call of its note, and the
// result must check with no diagnostics.
func TestSimpSuggest(t *testing.T) {
	src := `package p

func double(n Nat) Nat { n + n }

@simp
theorem DoubleZero() double(0) == 0 { rfl }

theorem A(n Nat, h n + 0 == 3) double(n) == n + n { simp? double }

theorem B(p, q Prop, hp p, hq q) p && (q || False) { simp? * }

theorem C(n Nat, h n + 0 == 3) double(n) + 0 == 6 {
	simp? double at *
	omega
}

theorem D(a, b Nat, h a == b) a + 1 + 1 == double(0) + b + 2 { simp? h }

theorem E(x Nat) (if x + 0 == x { 1 } else { 2 }) == 1 { simp? }
`
	dir := t.TempDir()
	var fset *syntax.FileSet
	check := func(src string) *diag.List {
		path := filepath.Join(dir, "p.gp")
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		fset, _, _ = sharedPrelude(t)
		return checkSource(t, fset, io.Discard, path)
	}
	diags := check(src)
	lines := strings.Split(src, "\n")
	call := regexp.MustCompile(`simp\?[^}\n]*`)
	n := 0
	for _, d := range diags.Diagnostics() {
		if d.Severity != diag.Note || !strings.HasPrefix(d.Msg, "try this: ") {
			t.Errorf("unexpected: %s", d.Msg)
			continue
		}
		line := fset.Position(d.Pos).Line - 1
		lines[line] = call.ReplaceAllString(lines[line], strings.TrimPrefix(d.Msg, "try this: ")+" ")
		n++
	}
	if n != 5 {
		t.Fatalf("%d notes, want 5", n)
	}
	again := strings.Join(lines, "\n")
	for _, d := range check(again).Diagnostics() {
		t.Errorf("%s: %s", fset.Position(d.Pos), d.Msg)
	}
	if t.Failed() {
		t.Logf("with the suggestions:\n%s", again)
	}
}

// TestAutoCache checks that auto does not search again a goal that failed
// at a depth: its -v notes say so.
func TestAutoCache(t *testing.T) {
	src := `package p

theorem T(a, b, c, d Prop, h1 a -> b, h2 a -> c, h3 b -> d, h4 c -> d) d {
	auto
}
`
	path := filepath.Join(t.TempDir(), "p.gp")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	fset, env, prelude := sharedPrelude(t)
	diags := diag.NewList(fset)
	f, _ := syntax.ParseFile(fset, path, []byte(src))
	Check(fset, []*syntax.SourceFile{f}, env, &Config{Universe: prelude, Verbose: true}, diags)
	cached := false
	for _, d := range diags.Diagnostics() {
		for _, n := range d.Notes {
			cached = cached || strings.Contains(n.Msg, "failed before")
		}
	}
	if !cached {
		var b strings.Builder
		diags.Print(&b, false)
		t.Errorf("no goal failed before:\n%s", b.String())
	}
}
