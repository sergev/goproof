package syntax

import (
	"os"
	"path/filepath"
	"testing"
)

func TestPositions(t *testing.T) {
	fset := NewFileSet()
	a := fset.AddFile("a.gp", []byte("package p\nfunc αβ(x Nat) Nat { x }\n\n\tℕ 𝔤"))
	b := fset.AddFile("b.gp", []byte(bom+"package q\nx"))
	empty := fset.AddFile("e.gp", nil)

	tests := []struct {
		f         *File
		off       int
		line, col int
	}{
		{a, 0, 1, 1},
		{a, 8, 1, 9},  // "p"
		{a, 9, 1, 10}, // newline
		{a, 10, 2, 1},
		{a, 15, 2, 6}, // α
		{a, 17, 2, 7}, // β, after a 2-byte rune
		{a, 19, 2, 8}, // "("
		{a, 37, 3, 1}, // empty line
		{a, 38, 4, 1}, // tab
		{a, 39, 4, 2}, // ℕ, 3 bytes
		{a, 43, 4, 4}, // 𝔤, 4 bytes
		{a, 47, 4, 5}, // end of file
		{b, 0, 1, 1},  // the BOM itself
		{b, 3, 1, 1},  // after the BOM
		{b, 4, 1, 2},
		{b, 13, 2, 1},
		{b, 14, 2, 2}, // end of file
		{empty, 0, 1, 1},
	}
	for _, tt := range tests {
		p := tt.f.Pos(tt.off)
		if fset.File(p) != tt.f {
			t.Errorf("%s:%d: wrong file", tt.f.Name(), tt.off)
		}
		got := fset.Position(p)
		want := Position{tt.f.Name(), tt.off, tt.line, tt.col}
		if got != want {
			t.Errorf("%s:%d: got %v, want %v", tt.f.Name(), tt.off, got, want)
		}
		if tt.f.Offset(p) != tt.off {
			t.Errorf("%s:%d: offset round-trip gives %d", tt.f.Name(), tt.off, tt.f.Offset(p))
		}
	}
	if fset.File(NoPos) != nil || fset.Position(NoPos).IsValid() {
		t.Error("NoPos has a file")
	}
	if fset.File(Pos(1<<30)) != nil {
		t.Error("position past the last file has a file")
	}
}

func TestPositionString(t *testing.T) {
	for _, tt := range []struct {
		p    Position
		want string
	}{
		{Position{"a.gp", 0, 3, 7}, "a.gp:3:7"},
		{Position{"", 0, 3, 7}, "3:7"},
		{Position{"a.gp", 0, 0, 0}, "a.gp"},
		{Position{}, "-"},
	} {
		if got := tt.p.String(); got != tt.want {
			t.Errorf("%#v: got %q, want %q", tt.p, got, tt.want)
		}
	}
}

func TestLines(t *testing.T) {
	fset := NewFileSet()
	f := fset.AddFile("a.gp", []byte(bom+"one\r\ntwo\n\nlast"))
	want := []string{"one", "two", "", "last"}
	if f.LineCount() != len(want) {
		t.Fatalf("got %d lines, want %d", f.LineCount(), len(want))
	}
	for i, w := range want {
		if got := string(f.Line(i + 1)); got != w {
			t.Errorf("line %d: got %q, want %q", i+1, got, w)
		}
	}
	if f.Line(0) != nil || f.Line(5) != nil {
		t.Error("line out of range is not nil")
	}
}

func TestCheckEncoding(t *testing.T) {
	fset := NewFileSet()
	tests := []struct {
		src  string
		offs []int
		msgs []string
	}{
		{bom + "package p", nil, nil},
		{"package p // ℕ", nil, nil},
		{"a\xffb", []int{1}, []string{"invalid UTF-8 encoding"}},
		{"a" + bom, []int{1}, []string{"byte order mark not at the start of the file"}},
		{bom + bom + "\xc0", []int{3, 6}, []string{"byte order mark not at the start of the file", "invalid UTF-8 encoding"}},
	}
	for _, tt := range tests {
		f := fset.AddFile("x.gp", []byte(tt.src))
		errs := CheckEncoding(f)
		if len(errs) != len(tt.offs) {
			t.Errorf("%q: got %d errors, want %d", tt.src, len(errs), len(tt.offs))
			continue
		}
		for i, e := range errs {
			if f.Offset(e.Pos) != tt.offs[i] || e.Msg != tt.msgs[i] {
				t.Errorf("%q: got %d: %s, want %d: %s", tt.src, f.Offset(e.Pos), e.Msg, tt.offs[i], tt.msgs[i])
			}
		}
	}
}

func TestReadFile(t *testing.T) {
	name := filepath.Join(t.TempDir(), "a.gp")
	if err := os.WriteFile(name, []byte("package p\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	fset := NewFileSet()
	f, err := ReadFile(fset, name)
	if err != nil {
		t.Fatal(err)
	}
	if f.Name() != name || f.Size() != 10 || f.LineCount() != 2 {
		t.Errorf("got %s, %d bytes, %d lines", f.Name(), f.Size(), f.LineCount())
	}
	if _, err := ReadFile(fset, name+".missing"); err == nil {
		t.Error("missing file read without error")
	}
}
