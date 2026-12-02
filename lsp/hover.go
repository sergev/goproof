package lsp

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"time"

	"goproof/elab"
	"goproof/module"
	"goproof/std"
	"goproof/syntax"
)

// errNotChecked is the failure of a query about a file that the last
// check did not elaborate.
var errNotChecked = errors.New("not checked")

// do runs f on the worker goroutine, the only one that may read the
// environment, between checks, and waits for it.
func (w *workspace) do(f func()) bool {
	done := make(chan struct{})
	select {
	case w.queries <- func() { defer close(done); f() }:
	case <-w.quit:
		return false
	}
	select {
	case <-done:
		return true
	case <-w.quit:
		return false
	}
}

// current makes sure that the last check is of the package of the
// document at path, scheduling one if not, and waits for the checks.
func (w *workspace) current(path string) {
	w.mu.Lock()
	last := w.lastKey
	w.mu.Unlock()
	if last != targetKey(path) {
		w.schedule(path)
	}
	w.fileSnapshot(path, 5*time.Second, nil)
}

// termAt returns the term recorded at off in the file path, by the last
// check: the innermost name, or else the innermost expression. It returns
// its span in the text checked.
func (w *workspace) termAt(path string, off int) (*elab.TermInfo, int, int, error) {
	if w.prev == nil || w.last != targetKey(path) || w.prev.Info == nil {
		return nil, 0, 0, errNotChecked
	}
	var best *elab.TermInfo
	var from, to int
	for i := range w.prev.Info.Terms {
		t := &w.prev.Info.Terms[i]
		f := w.fset.File(t.From)
		if f == nil || f.Name() != path {
			continue
		}
		a, b := f.Offset(t.From), f.Offset(t.To)
		if off < a || off > b {
			continue
		}
		named := t.Obj != nil || t.Local != "" || t.Package != ""
		if best == nil {
			best, from, to = t, a, b
			continue
		}
		bestNamed := best.Obj != nil || best.Local != "" || best.Package != ""
		if named && !bestNamed || named == bestNamed && b-a < to-from {
			best, from, to = t, a, b
		}
	}
	return best, from, to, nil
}

// fullName names an object for hover: its package path, unless it is of
// the prelude, and its kernel name.
func fullName(o *elab.Object) string {
	n := strings.Join(o.KName.Parts(), ".")
	if o.Kind == elab.ObjVar {
		return o.Name
	}
	if p := o.KName.Pkg(); p != "" && p != module.StdPrefix+"prelude" {
		n = p + "." + n
	}
	if o.Kind == elab.ObjField {
		n += "." + o.Name
	}
	return n
}

// hover answers textDocument/hover.
func (s *Server) hover(params json.RawMessage) (any, error) {
	var p textDocumentPosition
	if err := decode(params, &p); err != nil {
		return nil, err
	}
	d, ws := s.document(p.TextDocument.URI), s.workspace()
	if d == nil || ws == nil || d.Path == "" {
		return nil, nil
	}
	ws.current(d.Path)
	enc := s.positionEncoding()
	text := s.documentText(p.TextDocument.URI)
	cur := textDocument(text)
	var result any
	ws.do(func() {
		snap := ws.snaps[d.Path]
		if snap == nil {
			return
		}
		off := mapOffset(text, snap.text, cur.Offset(p.Position, enc))
		rng := func(from, to int) Range {
			return Range{cur.Position(mapOffset(snap.text, text, from), enc), cur.Position(mapOffset(snap.text, text, to), enc)}
		}
		t, from, to, err := ws.termAt(d.Path, off)
		if err != nil {
			return
		}
		var b strings.Builder
		switch {
		case t != nil && t.Obj != nil:
			fmt.Fprintf(&b, "```goproof\n%s %s %s\n```\n", t.Obj.Kind, fullName(t.Obj), t.Type())
			if doc := ws.docComment(t.Obj); doc != "" {
				b.WriteString("\n" + doc + "\n")
			}
		case t != nil && t.Package != "":
			fmt.Fprintf(&b, "```goproof\npackage %s\n```\n", t.Package)
		case t != nil && t.Local != "":
			fmt.Fprintf(&b, "```goproof\n%s %s\n```\n", t.Local, t.Type())
		case t != nil:
			fmt.Fprintf(&b, "```goproof\n%s\n```\n", t.Type())
		default:
			g := snap.goalsAt(off)
			if g == nil {
				return
			}
			b.WriteString(goalsMarkdown(g))
			from, to = g.from, g.to
		}
		result = map[string]any{
			"contents": map[string]any{"kind": "markdown", "value": b.String()},
			"range":    rng(from, to),
		}
	})
	return result, nil
}

// goalsMarkdown shows the goals of a tactic.
func goalsMarkdown(g *tacticSpan) string {
	var b strings.Builder
	show := func(label string, goals []string) {
		if len(goals) == 0 {
			fmt.Fprintf(&b, "%s: no goals\n\n", label)
			return
		}
		fmt.Fprintf(&b, "%s:\n```goproof\n%s\n```\n", label, strings.Join(goals, "\n\n"))
	}
	show("Before", g.before)
	if !g.failed {
		show("After", g.after)
	}
	return b.String()
}

// definition answers textDocument/definition.
func (s *Server) definition(params json.RawMessage) (any, error) {
	var p textDocumentPosition
	if err := decode(params, &p); err != nil {
		return nil, err
	}
	d, ws := s.document(p.TextDocument.URI), s.workspace()
	if d == nil || ws == nil || d.Path == "" {
		return nil, nil
	}
	ws.current(d.Path)
	enc := s.positionEncoding()
	text := s.documentText(p.TextDocument.URI)
	var result any
	ws.do(func() {
		snap := ws.snaps[d.Path]
		if snap == nil {
			return
		}
		off := mapOffset(text, snap.text, textDocument(text).Offset(p.Position, enc))
		t, _, _, err := ws.termAt(d.Path, off)
		if err != nil || t == nil || t.Obj == nil {
			return
		}
		file, offset, ok := t.Obj.Location(ws.fset)
		if !ok {
			return
		}
		path, src, err := ws.source(file)
		if err != nil {
			ws.s.log.Printf("definition: %v", err)
			return
		}
		doc := textDocument(src)
		end := tokenEnd(src, offset)
		result = Location{URI: pathURI(path), Range: Range{doc.Position(offset, enc), doc.Position(end, enc)}}
	})
	return result, nil
}

type textDocumentPosition struct {
	TextDocument struct {
		URI string `json:"uri"`
	} `json:"textDocument"`
	Position Position `json:"position"`
}

// source returns the path on disk of a file of the file set, and its
// text: an open document's, the file's on disk, or for the embedded
// standard library, that of its copy in the cache directory.
func (w *workspace) source(name string) (string, string, error) {
	path := name
	if !filepath.IsAbs(name) {
		rel, ok := strings.CutPrefix(filepath.ToSlash(name), module.StdPrefix)
		if !ok {
			return "", "", fmt.Errorf("no file %s", name)
		}
		dir, err := w.stdDirectory()
		if err != nil {
			return "", "", err
		}
		path = filepath.Join(dir, filepath.FromSlash(rel))
	}
	for _, d := range w.s.openDocuments() {
		if d.Path == path {
			return path, d.Text, nil
		}
	}
	src, err := os.ReadFile(path)
	return path, string(src), err
}

// stdDirectory returns the directory of the standard library on disk:
// the one the last check read, or a copy of the embedded one, written
// once to the cache directory (doc/Editor.md §4.3).
func (w *workspace) stdDirectory() (string, error) {
	if w.stdDir != "" {
		return w.stdDir, nil
	}
	h := sha256.New()
	var names []string
	fs.WalkDir(std.FS, ".", func(p string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() {
			names = append(names, p)
		}
		return nil
	})
	slices.Sort(names)
	for _, n := range names {
		src, _ := fs.ReadFile(std.FS, n)
		h.Write([]byte(n))
		h.Write(src)
	}
	base := w.s.opts.CacheDir
	if base == "" {
		base = filepath.Join(os.TempDir(), "goproof")
	}
	dir := filepath.Join(base, "std", hex.EncodeToString(h.Sum(nil))[:16])
	if _, err := os.Stat(filepath.Join(dir, "ok")); err == nil {
		return dir, nil
	}
	for _, n := range names {
		src, _ := fs.ReadFile(std.FS, n)
		p := filepath.Join(dir, filepath.FromSlash(n))
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			return "", err
		}
		os.Chmod(p, 0o644) // a copy left by an interrupted run
		if err := os.WriteFile(p, src, 0o444); err != nil {
			return "", err
		}
	}
	if err := os.WriteFile(filepath.Join(dir, "ok"), nil, 0o444); err != nil {
		return "", err
	}
	return dir, nil
}

// docComment returns the doc comment of the declaration of an object.
func (w *workspace) docComment(o *elab.Object) string {
	file, offset, ok := o.Location(w.fset)
	if !ok {
		return ""
	}
	_, src, err := w.source(file)
	if err != nil {
		return ""
	}
	fset := syntax.NewFileSet()
	f, _ := syntax.ParseFile(fset, file, []byte(src))
	sf := fset.File(f.Pos())
	if sf == nil {
		return ""
	}
	doc := ""
	syntax.Inspect(f, func(n syntax.Node) bool {
		if doc != "" {
			return false
		}
		if sf.Offset(n.Pos()) > offset || sf.Offset(n.End()) <= offset {
			return true
		}
		if g, ok := docOf(n, sf, offset); ok {
			doc = commentText(g)
			return false
		}
		return true
	})
	return doc
}

// docOf returns the doc comment of n if one of its names is at offset:
// n is a declaration, a field, a constructor, or a variable.
func docOf(n syntax.Node, f *syntax.File, offset int) (*syntax.CommentGroup, bool) {
	v := reflect.ValueOf(n)
	if v.Kind() != reflect.Pointer || v.Elem().Kind() != reflect.Struct {
		return nil, false
	}
	v = v.Elem()
	docField := v.FieldByName("Doc")
	if !docField.IsValid() {
		return nil, false
	}
	at := func(id *syntax.Ident) bool { return id != nil && f.Offset(id.Pos()) == offset }
	found := false
	if nf := v.FieldByName("Name"); nf.IsValid() {
		if id, ok := nf.Interface().(*syntax.Ident); ok && at(id) {
			found = true
		}
	}
	if nf := v.FieldByName("Names"); nf.IsValid() {
		if ids, ok := nf.Interface().([]*syntax.Ident); ok && slices.ContainsFunc(ids, at) {
			found = true
		}
	}
	if !found {
		return nil, false
	}
	g, _ := docField.Interface().(*syntax.CommentGroup)
	return g, g != nil
}

// commentText returns the text of a comment group, without the comment
// markers.
func commentText(g *syntax.CommentGroup) string {
	var lines []string
	for _, c := range g.List {
		t := c.Text
		if s, ok := strings.CutPrefix(t, "//"); ok {
			lines = append(lines, strings.TrimPrefix(s, " "))
		} else {
			t = strings.TrimSuffix(strings.TrimPrefix(t, "/*"), "*/")
			lines = append(lines, strings.TrimSpace(t))
		}
	}
	return strings.Join(lines, "\n")
}
