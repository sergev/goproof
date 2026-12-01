package diag

import (
	"bytes"
	"flag"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"goproof/syntax"
)

var update = flag.Bool("update", false, "update golden files")

func golden(t *testing.T, name string, got []byte) {
	t.Helper()
	path := filepath.Join("testdata", name)
	if *update {
		if err := os.WriteFile(path, got, 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	want, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, want) {
		t.Errorf("%s: got\n%s\nwant\n%s", name, got, want)
	}
}

// sample builds diagnostics out of order, over two files.
func sample() *List {
	fset := syntax.NewFileSet()
	bsrc := "package p\n\ntheorem T(a, b Nat, h a == b) b == a {\n\texact h\n}\n"
	asrc := "package p\n\nfunc nаt(x Nat) Nat { x }   // ℕ\nfunc f() Nat { 1.5 }"
	b := fset.AddFile("proof.gp", []byte(bsrc))
	a := fset.AddFile("a.gp", []byte(asrc))
	at := func(f *syntax.File, src, s string) syntax.Pos { return f.Pos(strings.Index(src, s)) }
	l := NewList(fset)
	h := at(b, bsrc, "h\n")
	l.Errorf(h, "type mismatch").
		Notef(h, "expected b == a").
		Notef(h, "found    a == b")
	l.Errorf(at(b, bsrc, "}"), "unsolved goals")
	l.Errorf(at(a, asrc, "1.5"), "floating-point literals are not supported")
	l.Warningf(at(a, asrc, "nаt"), "identifier nаt mixes Cyrillic with Latin letters")
	l.Errorf(syntax.NoPos, "no files")
	return l
}

func TestPrint(t *testing.T) {
	for _, tt := range []struct {
		name  string
		color bool
	}{{"plain.golden", false}, {"color.golden", true}} {
		var buf bytes.Buffer
		if err := sample().Print(&buf, tt.color); err != nil {
			t.Fatal(err)
		}
		golden(t, tt.name, buf.Bytes())
	}
}

func TestCount(t *testing.T) {
	l := sample()
	if l.ErrorCount() != 4 || l.Count(Warning) != 1 {
		t.Errorf("got %d errors, %d warnings", l.ErrorCount(), l.Count(Warning))
	}
	fset := syntax.NewFileSet()
	f := fset.AddFile("x.gp", []byte("abc"))
	l = NewList(fset)
	l.AddSyntax([]*syntax.Error{{Pos: f.Pos(1), Msg: "bad"}})
	if d := l.Diagnostics(); len(d) != 1 || d[0].Severity != Error || d[0].Msg != "bad" {
		t.Errorf("AddSyntax: got %v", d)
	}
}

func TestColorMode(t *testing.T) {
	var m ColorMode
	for _, s := range []string{"auto", "always", "never"} {
		if err := m.Set(s); err != nil || m.String() != s {
			t.Errorf("Set(%q): got %v, %v", s, m, err)
		}
	}
	if m.Set("sometimes") == nil {
		t.Error("invalid mode accepted")
	}
	f, err := os.CreateTemp(t.TempDir(), "out")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	t.Setenv("NO_COLOR", "")
	t.Setenv("TERM", "xterm")
	if !UseColor(ColorAlways, f) || UseColor(ColorNever, f) || UseColor(ColorAuto, f) {
		t.Error("wrong choice for a regular file")
	}
	t.Setenv("NO_COLOR", "1")
	if !UseColor(ColorAlways, f) {
		t.Error("NO_COLOR overrides always")
	}
}
