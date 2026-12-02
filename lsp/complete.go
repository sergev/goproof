package lsp

import (
	"encoding/json"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"

	"goproof/elab"
	"goproof/format"
	"goproof/syntax"
)

// formatting answers textDocument/formatting: one edit that replaces the
// document with its canonical form, none if it is formatted already or
// has a syntax error.
func (s *Server) formatting(params json.RawMessage) (any, error) {
	var p struct {
		TextDocument struct {
			URI string `json:"uri"`
		} `json:"textDocument"`
	}
	if err := decode(params, &p); err != nil {
		return nil, err
	}
	d := s.document(p.TextDocument.URI)
	if d == nil {
		return nil, nil
	}
	text := s.documentText(p.TextDocument.URI)
	out, err := format.Source(d.Path, []byte(text))
	if err != nil {
		return nil, nil // the diagnostics show the syntax error
	}
	edits := []any{}
	if string(out) != text {
		doc := textDocument(text)
		end := doc.Position(len(text), s.positionEncoding())
		edits = append(edits, map[string]any{"range": Range{Position{0, 0}, end}, "newText": string(out)})
	}
	return edits, nil
}

// LSP completion item kinds.
const (
	kindMethod      = 2
	kindFunction    = 3
	kindConstructor = 4
	kindField       = 5
	kindVariable    = 6
	kindClass       = 7
	kindInterface   = 8
	kindModule      = 9
	kindKeyword     = 14
	kindStruct      = 22
)

// completionItem is an item of a completion list.
type completionItem struct {
	Label  string `json:"label"`
	Kind   int    `json:"kind"`
	Detail string `json:"detail,omitempty"`
}

// maxDetails bounds the items whose types are printed.
const maxDetails = 200

// completion answers textDocument/completion (doc/Editor.md §8).
func (s *Server) completion(params json.RawMessage) (any, error) {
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
	off := textDocument(text).Offset(p.Position, enc)
	start := off
	for start > 0 {
		r, size := utf8.DecodeLastRuneInString(text[:start])
		if r != '_' && !unicode.IsLetter(r) && !unicode.IsDigit(r) {
			break
		}
		start -= size
	}
	prefix := text[start:off]
	var items []completionItem
	ws.do(func() { items = ws.complete(d.Path, text, start, prefix) })
	return map[string]any{"isIncomplete": false, "items": nonNilItems(items)}, nil
}

func nonNilItems(items []completionItem) []completionItem {
	if items == nil {
		return []completionItem{}
	}
	return items
}

// complete returns the completions of prefix, which starts at start in
// text, the document at path.
func (w *workspace) complete(path, text string, start int, prefix string) []completionItem {
	snap := w.snaps[path]
	if snap == nil || w.prev == nil || w.last != targetKey(path) {
		return nil
	}
	pkg := w.prev
	var items []completionItem
	seen := map[string]bool{}
	add := func(label string, kind int, detail func() string) {
		if !strings.HasPrefix(label, prefix) || label == "_" || seen[label] || strings.HasPrefix(label, "_") {
			return
		}
		seen[label] = true
		it := completionItem{Label: label, Kind: kind}
		if detail != nil && len(items) < maxDetails {
			it.Detail = detail()
		}
		items = append(items, it)
	}
	addObject := func(o *elab.Object) {
		add(o.Name, objectKind(o), func() string { return pkg.TypeOf(o) })
	}
	// After a dot: the members of what is before it.
	if start > 0 && text[start-1] == '.' {
		recv := mapOffset(text, snap.text, start-1)
		var best *elab.TermInfo
		for i := range pkg.Info.Terms {
			t := &pkg.Info.Terms[i]
			f := w.fset.File(t.From)
			if f == nil || f.Name() != path || f.Offset(t.To) != recv {
				continue
			}
			switch {
			case best == nil, t.Package != "" && best.Package == "",
				t.Obj != nil && best.Obj == nil && best.Package == "",
				t.From < best.From && best.Package == "" && (best.Obj == nil) == (t.Obj == nil):
				best = t
			}
		}
		switch {
		case best != nil && best.Package != "":
			w.packageMembers(best.Package, addObject)
		case best != nil:
			for _, o := range best.Members() {
				addObject(o)
			}
		default:
			// What is before the dot is new: take it from the text.
			w.textMembers(snap, text, start-1, addObject)
		}
		sortItems(items)
		return items
	}
	// In a proof: the hypotheses, and the tactics at the start of one.
	off := mapOffset(text, snap.text, start)
	if g := snap.goalsAt(off); g != nil {
		goals := g.before
		if g.to <= off && !g.failed {
			goals = g.after
		}
		if len(goals) > 0 {
			for _, line := range strings.Split(goals[0], "\n") {
				if name, typ, ok := strings.Cut(line, " "); ok && name != "|-" {
					add(name, kindVariable, func() string { return typ })
				}
			}
		}
		if atTacticStart(text, start) {
			for _, name := range syntax.TacticNames {
				add(name, kindKeyword, nil)
			}
			for _, name := range []string{"exists", "for", "if", "sorry"} {
				add(name, kindKeyword, nil)
			}
		}
	}
	for _, o := range pkg.Scope {
		addObject(o)
	}
	for _, name := range importNames(text) {
		add(name, kindModule, nil)
	}
	if w.prelude != nil {
		for name, o := range w.prelude.Scope {
			if isExported(name) {
				addObject(o)
			}
		}
	}
	for _, kw := range syntax.Keywords() {
		add(kw, kindKeyword, nil)
	}
	sortItems(items)
	return items
}

func sortItems(items []completionItem) {
	slices.SortStableFunc(items, func(a, b completionItem) int { return strings.Compare(a.Label, b.Label) })
}

// atTacticStart reports whether a tactic may start at off: the line
// before it is blank, or it follows "{" or ";".
func atTacticStart(text string, off int) bool {
	i := off
	for i > 0 && (text[i-1] == ' ' || text[i-1] == '\t') {
		i--
	}
	return i == 0 || strings.IndexByte("\n{;", text[i-1]) >= 0
}

// importNames returns the names of the packages that a file imports.
func importNames(text string) []string {
	var names []string
	for _, imp := range importPaths(text) {
		names = append(names, imp[0])
	}
	return names
}

// importPaths returns the names and paths of the packages that a file
// imports, but not those imported with a dot.
func importPaths(text string) [][2]string {
	f, _ := syntax.ParseFile(syntax.NewFileSet(), "f.gp", []byte(text))
	if f == nil {
		return nil
	}
	var out [][2]string
	for _, d := range f.Imports {
		for _, s := range d.Specs {
			name := s.Path[strings.LastIndexByte(s.Path, '/')+1:]
			switch n := s.Name.(type) {
			case *syntax.NamedImport:
				name = n.Name.Name
			case *syntax.DotImport:
				continue
			}
			out = append(out, [2]string{name, s.Path})
		}
	}
	return out
}

func objectKind(o *elab.Object) int {
	switch o.Kind {
	case elab.ObjFunc, elab.ObjTheorem, elab.ObjAxiom, elab.ObjInstance:
		if o.Parent != nil {
			return kindMethod
		}
		return kindFunction
	case elab.ObjCtor:
		return kindConstructor
	case elab.ObjField:
		return kindField
	case elab.ObjVar:
		return kindVariable
	case elab.ObjInterface:
		return kindInterface
	case elab.ObjStruct:
		return kindStruct
	}
	return kindClass
}

// isExported reports whether name is exported (spec §6.3).
func isExported(name string) bool {
	r, _ := utf8.DecodeRuneInString(name)
	return unicode.Is(unicode.Lu, r) || unicode.Is(unicode.Lt, r)
}

// packageMembers adds the exported names of the imported package path.
func (w *workspace) packageMembers(path string, add func(*elab.Object)) {
	for _, c := range w.stack {
		if c.path == path {
			for name, o := range c.pkg.Scope {
				if isExported(name) {
					add(o)
				}
			}
		}
	}
}

// textMembers adds the members of the name that ends at dot in text, which
// the last check did not see: an imported package, a hypothesis, whose
// type names a type, or a type.
func (w *workspace) textMembers(snap *fileSnapshot, text string, dot int, add func(*elab.Object)) {
	start := dot
	for start > 0 {
		r, size := utf8.DecodeLastRuneInString(text[:start])
		if r != '_' && !unicode.IsLetter(r) && !unicode.IsDigit(r) {
			break
		}
		start -= size
	}
	name := text[start:dot]
	if name == "" {
		return
	}
	pkg := w.prev
	for _, imp := range importPaths(text) {
		if imp[0] == name {
			w.packageMembers(imp[1], add)
			return
		}
	}
	lookup := func(n string) *elab.Object {
		if o := pkg.Scope[n]; o != nil {
			return o
		}
		if w.prelude != nil {
			return w.prelude.Scope[n]
		}
		return nil
	}
	isType := func(o *elab.Object) bool {
		return o != nil && (o.Kind == elab.ObjInductive || o.Kind == elab.ObjStruct || o.Kind == elab.ObjInterface)
	}
	if g := snap.goalsAt(mapOffset(text, snap.text, start)); g != nil {
		goals := g.before
		if len(goals) == 0 {
			goals = g.after
		}
		if len(goals) > 0 {
			for _, line := range strings.Split(goals[0], "\n") {
				if h, typ, ok := strings.Cut(line, " "); ok && h == name {
					head := typ
					if i := strings.IndexAny(head, "[( "); i >= 0 {
						head = head[:i]
					}
					if o := lookup(head); isType(o) {
						for _, m := range pkg.Members(o, true) {
							add(m)
						}
					}
					return
				}
			}
		}
	}
	if o := lookup(name); isType(o) {
		for _, m := range pkg.Members(o, false) {
			add(m)
		}
	}
}
