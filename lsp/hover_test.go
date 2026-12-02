package lsp

import (
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"goproof/elab"
	"goproof/limit"
	"goproof/syntax"
)

// at returns the position of the first occurrence of marker in text,
// after the first occurrence of after, plus delta bytes.
func at(t *testing.T, text, after, marker string, delta int) Position {
	t.Helper()
	i := strings.Index(text, after)
	j := strings.Index(text[i:], marker)
	if i < 0 || j < 0 {
		t.Fatalf("no %q after %q", marker, after)
	}
	return textDocument(text).Position(i+j+delta, encUTF16)
}

func TestHoverDefinition(t *testing.T) {
	bText := `package b

// Two is two.
func Two() Nat { 2 }

// Point is a point.
type Point struct {
	// X is the abscissa.
	X Nat
	Y Nat
}

type Colored struct {
	Point
	C Nat
}
`
	aText := `package a

import "example.com/t/b"

var [n Nat]

// Double doubles.
func Double(m Nat) Nat { m + m }

theorem T() Double(b.Two()) == 4 { rfl }

theorem U(p b.Colored) p.X == p.Point.X { rfl }

theorem V() n + 0 == n { omega }

theorem W(f func(Nat) Nat, h 1 == 2) f(1) == f(2) { exact CongrArg(f, h) }
`
	root := writeModule(t, map[string]string{
		"goproof.mod": "module example.com/t\n",
		"a/a.gp":      aText,
		"b/b.gp":      bText,
	})
	cacheDir := t.TempDir()
	c := newClient(t, Options{CacheDir: cacheDir})
	c.initialize()
	uri := c.open(filepath.Join(root, "a", "a.gp"), aText)
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Fatalf("diagnostics:\n%s", messages(ds))
	}
	hover := func(pos Position) string {
		t.Helper()
		m := c.request("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos})
		if m.Error != nil {
			t.Fatalf("hover: %v", m.Error)
		}
		var r struct {
			Contents struct{ Value string }
		}
		json.Unmarshal(m.Result, &r)
		return r.Contents.Value
	}
	definition := func(pos Position) Location {
		t.Helper()
		m := c.request("textDocument/definition", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": pos})
		if m.Error != nil {
			t.Fatalf("definition: %v", m.Error)
		}
		var l Location
		json.Unmarshal(m.Result, &l)
		return l
	}
	tests := []struct {
		after, marker string
		hover         []string // substrings of the hover
		file          string   // of the definition, or "" for none
		line          int      // its line, from 0
	}{
		{"theorem T", "Double", []string{"function example.com/t/a.Double", "Nat -> Nat", "Double doubles."}, "a/a.gp", 7},
		{"theorem T", "Two", []string{"function example.com/t/b.Two", "Two is two."}, "b/b.gp", 3},
		{"theorem U", "b.Colored", []string{"type example.com/t/b.Colored"}, "b/b.gp", 12},
		{"theorem U", "p.X ", []string{"p b.Colored"}, "", 0},
		{"theorem U", ".X", []string{"field", "Nat", "X is the abscissa."}, "b/b.gp", 8},
		{"theorem V", "n +", []string{"variable n Nat"}, "a/a.gp", 4},
		{"theorem W", "CongrArg", []string{"theorem CongrArg"}, "std", 0},
		{"theorem V", "omega", []string{"Before:", "|- n + 0 == n", "After: no goals"}, "", 0},
		{"theorem T", "== 4", []string{"Prop"}, "", 0},
	}
	for _, tt := range tests {
		delta := 1 // on the name after a dot, unless the marker ends with a space
		if i := strings.LastIndexByte(tt.marker, '.'); i >= 0 && !strings.HasSuffix(tt.marker, " ") {
			delta = i + 1
		}
		pos := at(t, aText, tt.after, tt.marker, delta)
		h := hover(pos)
		for _, want := range tt.hover {
			if !strings.Contains(h, want) {
				t.Errorf("hover on %s in %s: no %q in:\n%s", tt.marker, tt.after, want, h)
			}
		}
		l := definition(pos)
		switch {
		case tt.file == "":
			if l.URI != "" {
				t.Errorf("definition of %s: %+v", tt.marker, l)
			}
		case tt.file == "std":
			p := uriPath(l.URI)
			if !strings.HasPrefix(p, cacheDir) {
				t.Errorf("definition of %s: %s, not in the cache directory", tt.marker, p)
				continue
			}
			src, err := os.ReadFile(p)
			if err != nil {
				t.Fatal(err)
			}
			line := strings.Split(string(src), "\n")[l.Range.Start.Line]
			if !strings.HasPrefix(line[l.Range.Start.Character:], "CongrArg") {
				t.Errorf("definition of %s: line %q", tt.marker, line)
			}
			if info, err := os.Stat(p); err != nil || info.Mode().Perm()&0o222 != 0 {
				t.Errorf("the copy of the standard library is writable: %v", info.Mode())
			}
		default:
			if want := pathURI(filepath.Join(root, filepath.FromSlash(tt.file))); l.URI != want || l.Range.Start.Line != tt.line {
				t.Errorf("definition of %s: %+v, want %s:%d", tt.marker, l, tt.file, tt.line)
			}
		}
	}
	c.request("shutdown", nil)
	c.exit()

	// A new session loads b from the cache: its objects keep their
	// positions.
	c = newClient(t, Options{CacheDir: cacheDir})
	c.initialize()
	uri = c.open(filepath.Join(root, "a", "a.gp"), aText)
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Fatalf("diagnostics:\n%s", messages(ds))
	}
	if l := definition(at(t, aText, "theorem T", "Two", 1)); l.URI != pathURI(filepath.Join(root, "b", "b.gp")) || l.Range.Start.Line != 3 {
		t.Errorf("definition in a package from the cache: %+v", l)
	}
	if h := hover(at(t, aText, "theorem T", "Two", 1)); !strings.Contains(h, "Two is two.") {
		t.Errorf("hover in a package from the cache:\n%s", h)
	}
	c.request("shutdown", nil)
	c.exit()
}

// TestHoverEverywhere checks that every name in a proof of the exercises
// has a type, and every name of an object a definition.
func TestHoverEverywhere(t *testing.T) {
	path, _ := filepath.Abs("../examples/exercises/sort.gp")
	s := NewServer(strings.NewReader(""), io.Discard, Options{CacheDir: t.TempDir()})
	w := makeWorkspace(s)
	if !w.check(path, nil, limit.New(0)) || w.result.pkg == nil {
		t.Fatal("not checked")
	}
	text := w.snaps[path].text
	fset := syntax.NewFileSet()
	f, _ := syntax.ParseFile(fset, path, []byte(text))
	file := fset.File(f.Pos())
	var bad []string
	n := 0
	check := func(id *syntax.Ident) {
		n++
		off := file.Offset(id.Pos())
		line := textDocument(text).Position(off, encUTF8).Line + 1
		ti, _, _, err := w.termAt(path, off)
		if err == nil && ti != nil && ti.Package != "" {
			return
		}
		if err != nil || ti == nil || ti.Obj == nil && ti.Local == "" || ti.Type() == "" {
			bad = append(bad, fmt.Sprintf("%d:%s: no type", line, id.Name))
			return
		}
		if ti.Obj != nil {
			file, offset, ok := ti.Obj.Location(w.fset)
			if !ok {
				if builtin := ti.Obj.KName.Parts()[0]; builtin == "Nat" || builtin == "Bool" {
					return // the kernel's, with no source
				}
				bad = append(bad, fmt.Sprintf("%d:%s: no definition", line, id.Name))
				return
			}
			// A constructor generated for a structure is at its name.
			name := ti.Obj.Name
			if ti.Obj.Kind == elab.ObjCtor && ti.Obj.Parent != nil && !strings.HasPrefix(src(w, file)[offset:], name) {
				name = ti.Obj.Parent.Name
			}
			if _, src, err := w.source(file); err != nil || !strings.HasPrefix(src[offset:], name) {
				bad = append(bad, fmt.Sprintf("%d:%s: definition at %s:%d", line, id.Name, file, offset))
			}
		}
	}
	syntax.Inspect(f, func(nd syntax.Node) bool {
		switch x := nd.(type) {
		case *syntax.Name:
			check(&syntax.Ident{NamePos: x.Pos(), Name: x.Name})
		case *syntax.Select:
			check(x.Sel)
		}
		return true
	})
	if len(bad) > 0 {
		t.Errorf("%d of %d names:\n%s", len(bad), n, strings.Join(bad, "\n"))
	}
}

func src(w *workspace, file string) string {
	_, s, _ := w.source(file)
	return s
}
