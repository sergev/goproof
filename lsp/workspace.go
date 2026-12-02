package lsp

import (
	"bytes"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime/debug"
	"slices"
	"strings"
	"sync"
	"time"

	"goproof/cache"
	"goproof/diag"
	"goproof/elab"
	"goproof/kernel"
	"goproof/limit"
	"goproof/module"
	"goproof/std"
	"goproof/syntax"
)

// debounce is the pause after a change before a check starts, so that
// fast typing does not start a check per keystroke.
const debounce = 25 * time.Millisecond

// snapshotPeriod is the least time between the snapshots that a check
// makes as it goes on.
const snapshotPeriod = 20 * time.Millisecond

// maxParsed bounds the sources parsed into the file set of a session,
// which keeps them all: past it, the next check starts afresh.
var maxParsed = 256 << 20

// workspace checks the packages of the open documents, in a goroutine of
// its own that owns the environment (doc/Editor.md §4).
type workspace struct {
	s    *Server
	wake chan struct{}
	quit chan struct{}
	done chan struct{}

	mu      sync.Mutex               // guards what follows
	dirty   map[string]bool          // paths of documents whose packages to check
	guard   *limit.Guard             // of the check running, or nil
	busy    bool                     // checks are scheduled or running
	snaps   map[string]*fileSnapshot // by path
	lastKey string                   // last, for other goroutines

	queries chan func() // run by the worker between checks

	// Owned by the worker goroutine.
	fset      *syntax.FileSet
	env       *kernel.Env
	prelude   *elab.Package
	base      int           // the record count after the prelude
	stack     []*checkedPkg // the imports in env, in order
	deps      map[string]map[string]bool
	pathOf    map[string]string       // the import path of each target, by key
	published map[string][]Diagnostic // the diagnostics published, by URI
	checks    int                     // the checks done, for tests
	// last is the target checked last, and prev its package: its records
	// follow the imports in the environment, and the next check of the
	// same target puts back those that did not change (elab.Config.Prev).
	last   string
	prev   *elab.Package
	stdDir string // the standard library on disk that the last check read, or ""

	result checkResult // of the last check, for tests
	parsed int         // the bytes of sources parsed into fset
	resets int         // the fresh starts after the first, for tests
}

// checkResult is what a check found.
type checkResult struct {
	diags *diag.List
	pkg   *elab.Package // nil if it was not elaborated
	start int           // its first record
}

// checkedPkg is a package in the environment, checked as an import.
type checkedPkg struct {
	path string
	key  string
	pkg  *elab.Package
	end  int // the record count after it
}

func newWorkspace(s *Server) *workspace {
	w := makeWorkspace(s)
	go w.run()
	return w
}

// makeWorkspace returns a workspace whose worker is not started.
func makeWorkspace(s *Server) *workspace {
	return &workspace{
		s:         s,
		wake:      make(chan struct{}, 1),
		quit:      make(chan struct{}),
		done:      make(chan struct{}),
		dirty:     map[string]bool{},
		deps:      map[string]map[string]bool{},
		pathOf:    map[string]string{},
		published: map[string][]Diagnostic{},
		queries:   make(chan func()),
	}
}

// schedule asks for a check of the packages of the documents at paths,
// and of the packages that import them, canceling the check running.
func (w *workspace) schedule(paths ...string) {
	w.mu.Lock()
	for _, p := range paths {
		if p != "" {
			w.dirty[p] = true
		}
	}
	if w.guard != nil {
		w.guard.Cancel()
	}
	w.busy = true
	w.mu.Unlock()
	select {
	case w.wake <- struct{}{}:
	default:
	}
}

// stop stops the worker, canceling its check, and waits for it.
func (w *workspace) stop() {
	w.mu.Lock()
	if w.guard != nil {
		w.guard.Cancel()
	}
	w.mu.Unlock()
	close(w.quit)
	<-w.done
}

func (w *workspace) run() {
	defer close(w.done)
	for {
		select {
		case <-w.quit:
			return
		case q := <-w.queries:
			q()
			continue
		case <-w.wake:
		}
		// Wait for the typing to pause.
		for {
			select {
			case <-w.quit:
				return
			case <-w.wake:
				continue
			case <-time.After(debounce):
			}
			break
		}
		w.checkDirty()
	}
}

// checkDirty checks the packages of the dirty documents, and those of
// the open documents that import them.
func (w *workspace) checkDirty() {
	w.mu.Lock()
	dirty := w.dirty
	w.dirty = map[string]bool{}
	guard := limit.New(w.s.opts.MaxMem)
	guard.Timeout = w.s.opts.Timeout
	w.guard = guard
	w.mu.Unlock()
	defer func() {
		w.mu.Lock()
		w.guard = nil
		w.busy = len(w.dirty) > 0
		w.mu.Unlock()
	}()

	docs := w.s.openDocuments()
	var targets []string // keys, in order
	files := map[string]string{}
	add := func(path string) {
		if k := targetKey(path); !slices.Contains(targets, k) {
			targets = append(targets, k)
			files[k] = path
		}
	}
	for path := range dirty {
		add(path)
	}
	slices.Sort(targets)
	// The open documents of packages that import a changed one.
	var changed []string
	for _, k := range targets {
		if ip := w.pathOf[k]; ip != "" {
			changed = append(changed, ip)
		}
	}
	for _, d := range docs {
		if d.Path == "" {
			continue
		}
		k := targetKey(d.Path)
		for _, ip := range changed {
			if w.deps[k][ip] {
				add(d.Path)
			}
		}
	}
	overlay := map[string][]byte{}
	for _, d := range docs {
		if d.Path != "" {
			overlay[d.Path] = []byte(d.Text)
		}
	}
	for i, k := range targets {
		guard.Reset()
		if !w.check(files[k], overlay, guard) {
			// Canceled: check the rest with the next change.
			w.mu.Lock()
			for _, k := range targets[i:] {
				w.dirty[files[k]] = true
			}
			w.mu.Unlock()
			return
		}
	}
}

// targetKey names the package of a document: its directory, or the
// file itself if it is checked alone.
func targetKey(path string) string {
	if alone(path) {
		return "file:" + path
	}
	return "dir:" + filepath.Dir(path)
}

// alone reports whether a file is checked as a package of its own: one
// in a testdata directory, which goproof check skips and whose files
// errorcheck_test.go checks one by one.
func alone(path string) bool {
	return slices.Contains(strings.Split(filepath.ToSlash(filepath.Dir(path)), "/"), "testdata")
}

// check checks the package of the document at path, and publishes the
// diagnostics of its files and of the imports checked with it. It
// returns false if the check was canceled.
func (w *workspace) check(path string, overlay map[string][]byte, guard *limit.Guard) (ok bool) {
	start := time.Now()
	defer func() {
		if r := recover(); r != nil {
			// A bug in the checker: report it, and start afresh.
			w.s.log.Printf("panic checking %s: %v\n%s", path, r, debug.Stack())
			w.reset()
			ok = true
		}
	}()
	if w.env != nil && w.tooLarge(guard) {
		w.s.log.Printf("starting afresh: %d bytes parsed, %d bytes of heap", w.parsed, guard.Heap())
		w.env = nil
		w.resets++
	}
	if w.env == nil {
		if err := w.reset(); err != nil {
			w.s.log.Printf("loading the prelude: %v", err)
			return true
		}
	}
	dir := filepath.Dir(path)
	diags := diag.NewList(w.fset)
	mod, err := module.FindModule(dir)
	if err != nil {
		diags.Errorf(syntax.NoPos, "%v", err)
	}
	l := &module.Loader{Fset: w.fset, Diags: diags, Module: mod, Std: std.FS, Overlay: overlay}
	if root := module.StdRoot(dir); root != "" {
		l.Std, l.StdDir = os.DirFS(root), root
	}
	w.stdDir = l.StdDir
	var p *module.Package
	if err == nil {
		if alone(path) {
			p = l.LoadFiles([]string{path})
		} else {
			p = l.LoadDir(dir)
		}
	}
	for _, q := range l.Order() {
		for _, f := range q.Files {
			if file := w.fset.File(f.Pos()); file != nil {
				w.parsed += file.Size()
			}
		}
	}
	key := targetKey(path)
	var checked []*module.Package // whose files get diagnostics
	if p != nil {
		checked = append(checked, p)
		w.pathOf[key] = p.Path
		deps := map[string]bool{}
		for _, q := range l.Order() {
			if q != p {
				deps[q.Path] = true
			}
		}
		w.deps[key] = deps
	}
	if p != nil && diags.ErrorCount() == 0 {
		var prev *elab.Package
		if w.last == key {
			prev = w.prev
		}
		w.last, w.prev = "", nil
		pkg, more, stopped := w.elaborate(l, p, diags, guard, prev)
		if pkg != nil {
			w.last, w.prev = key, pkg
		}
		w.mu.Lock()
		w.lastKey = w.last
		w.mu.Unlock()
		if stopped {
			return false
		}
		checked = append(checked, more...)
		w.result = checkResult{diags, pkg, w.end()}
		w.setSnapshots(snapshot(w.fset, p.Files, pkg.Info))
	} else {
		w.result = checkResult{diags, nil, w.end()}
	}
	w.checks++
	w.publish(path, checked, diags)
	w.s.log.Printf("checked %s in %v", path, time.Since(start).Round(time.Millisecond))
	return true
}

// tooLarge reports whether the session should start afresh: the file set
// has grown past maxParsed, or the heap past half the memory limit, as
// it does with the checkers that proofs taken over keep alive.
func (w *workspace) tooLarge(guard *limit.Guard) bool {
	return w.parsed > maxParsed || guard.MaxMem > 0 && guard.Heap() > guard.MaxMem/2
}

// reset starts a new environment with the prelude.
func (w *workspace) reset() error {
	w.parsed = 0
	w.fset = syntax.NewFileSet()
	w.env = kernel.NewEnv()
	w.stack = nil
	w.last, w.prev = "", nil
	prelude, err := elab.LoadPrelude(w.fset, w.env)
	if err != nil {
		w.env = nil
		return err
	}
	w.prelude = prelude
	w.base = len(w.env.Records())
	return nil
}

// elaborate checks the imports of p that changed, then p, in env, from
// prev, its previous check. It returns p's package, the imports it
// checked, and whether the check was canceled.
func (w *workspace) elaborate(l *module.Loader, p *module.Package, diags *diag.List, guard *limit.Guard, prev *elab.Package) (*elab.Package, []*module.Package, bool) {
	order := l.Order()
	keys := map[string]string{}
	for _, q := range order {
		if q == p || q.Path == "" {
			continue
		}
		importKeys := map[string]string{}
		for _, imp := range q.Imports {
			importKeys[imp.Path] = keys[imp.Path]
		}
		keys[q.Path] = cache.Key(q.Path, sources(w.fset, q), importKeys)
	}
	// Keep the imports checked before whose keys have not changed, up to
	// the first that did, or that is p.
	n := 0
	for n < len(w.stack) {
		c := w.stack[n]
		if k, ok := keys[c.path]; (ok && k != c.key) || c.path == p.Path {
			break
		}
		n++
	}
	w.stack = w.stack[:n]
	w.env.Truncate(w.end())
	checked := map[string]*elab.Package{}
	for _, c := range w.stack {
		checked[c.path] = c.pkg
	}
	conf := func(q *module.Package, out io.Writer) (*elab.Config, []*elab.Package) {
		imports := map[string]*elab.Package{}
		var list []*elab.Package
		for _, imp := range q.Imports {
			imports[imp.Path] = checked[imp.Path]
			list = append(list, checked[imp.Path])
		}
		return &elab.Config{Path: q.Path, Universe: w.prelude, Imports: imports, Out: out, Interrupt: guard.Check, Begin: guard.Begin}, list
	}
	w.env.SetInterrupt(guard.Check)
	var more []*module.Package
	for _, q := range order {
		if q == p || q.Path == "" || checked[q.Path] != nil {
			continue
		}
		start, errs := len(w.env.Records()), diags.Len()
		c, list := conf(q, io.Discard)
		var pkg *elab.Package
		if dir := w.s.opts.CacheDir; dir != "" {
			pkg, _, _ = cache.Use(w.env, w.prelude, list, dir, q.Path, keys[q.Path])
		}
		if pkg == nil {
			var buf bytes.Buffer
			c.Out = &buf
			pkg = elab.Check(w.fset, q.Files, w.env, c, diags)
			if canceled(guard) {
				w.env.Truncate(start)
				return nil, nil, true
			}
			if dir := w.s.opts.CacheDir; dir != "" && diags.Len() == errs {
				e := &cache.Entry{Key: keys[q.Path], Records: w.env.Records()[start:], View: pkg.View(), Output: buf.Bytes()}
				cache.Store(dir, q.Path, e) // a failure only loses the cache
			}
			more = append(more, q)
		}
		guard.Reset()
		checked[q.Path] = pkg
		w.stack = append(w.stack, &checkedPkg{path: q.Path, key: keys[q.Path], pkg: pkg, end: len(w.env.Records())})
	}
	c, _ := conf(p, io.Discard)
	c.Prev, c.Info = prev, &elab.Info{}
	// While the check goes on, the goals of the declarations checked so
	// far, for requests about them (doc/Editor.md §7.2).
	last := time.Now()
	c.Checked = func() {
		if time.Since(last) >= snapshotPeriod {
			w.setSnapshots(snapshot(w.fset, p.Files, c.Info))
			last = time.Now()
		}
	}
	pkg := elab.Check(w.fset, p.Files, w.env, c, diags)
	if canceled(guard) {
		// The records checked so far, and those of prev that the
		// environment still keeps after them, serve the next check.
		w.env.Truncate(w.end())
		pkg.KeepProofs(prev)
		return pkg, nil, true
	}
	w.s.log.Printf("%s: %d declarations put back", p.Path, pkg.Readded)
	return pkg, more, false
}

// canceled reports whether the guard's check was canceled.
func canceled(g *limit.Guard) bool { return g.Err() == limit.ErrCanceled }

// end returns the record count after the imports kept.
func (w *workspace) end() int {
	if len(w.stack) == 0 {
		return w.base
	}
	return w.stack[len(w.stack)-1].end
}

// sources returns the contents of the files of p.
func sources(fset *syntax.FileSet, p *module.Package) map[string][]byte {
	out := map[string][]byte{}
	for _, f := range p.Files {
		if file := fset.File(f.Pos()); file != nil {
			out[f.Filename] = file.Src()
		}
	}
	return out
}

// Diagnostic is a diagnostic in LSP.
type Diagnostic struct {
	Range              Range                          `json:"range"`
	Severity           int                            `json:"severity"`
	Source             string                         `json:"source"`
	Message            string                         `json:"message"`
	RelatedInformation []DiagnosticRelatedInformation `json:"relatedInformation,omitempty"`
}

// DiagnosticRelatedInformation is a note of a diagnostic.
type DiagnosticRelatedInformation struct {
	Location Location `json:"location"`
	Message  string   `json:"message"`
}

// Location is a range in a document.
type Location struct {
	URI   string `json:"uri"`
	Range Range  `json:"range"`
}

// LSP severities.
const (
	severityError   = 1
	severityWarning = 2
	severityInfo    = 3
)

// publish publishes the diagnostics of the files of the packages
// checked, each file's list in full, and an empty list for those whose
// diagnostics went away. The document checked always gets its list;
// other files only when it changed. Diagnostics with no position go to the document
// at path.
func (w *workspace) publish(path string, checked []*module.Package, diags *diag.List) {
	enc := w.s.positionEncoding()
	byURI := map[string][]Diagnostic{}
	for _, p := range checked {
		for _, f := range p.Files {
			if uri := w.fileURI(f.Filename); uri != "" {
				byURI[uri] = []Diagnostic{}
			}
		}
	}
	docURI := pathURI(path)
	if _, ok := byURI[docURI]; !ok {
		byURI[docURI] = []Diagnostic{}
	}
	for _, d := range diags.Diagnostics() {
		loc, ok := w.location(d.Pos, enc)
		if !ok {
			loc = Location{URI: docURI}
		}
		ld := Diagnostic{Range: loc.Range, Severity: severity(d.Severity), Source: "goproof", Message: d.Msg}
		for _, n := range d.Notes {
			nloc, ok := w.location(n.Pos, enc)
			if !ok {
				ld.Message += "\n" + n.Msg
				continue
			}
			ld.RelatedInformation = append(ld.RelatedInformation, DiagnosticRelatedInformation{nloc, n.Msg})
		}
		byURI[loc.URI] = append(byURI[loc.URI], ld)
	}
	uris := make([]string, 0, len(byURI))
	for uri := range byURI {
		uris = append(uris, uri)
	}
	slices.Sort(uris)
	for _, uri := range uris {
		list := byURI[uri]
		if old, ok := w.published[uri]; ok && sameDiagnostics(old, list) && uri != docURI {
			continue
		}
		if len(list) == 0 && w.published[uri] == nil && uri != docURI {
			continue // nothing to clear
		}
		w.published[uri] = list
		w.s.notify("textDocument/publishDiagnostics", map[string]any{"uri": uri, "diagnostics": list})
	}
}

func sameDiagnostics(a, b []Diagnostic) bool {
	return fmt.Sprint(a) == fmt.Sprint(b)
}

func severity(s diag.Severity) int {
	switch s {
	case diag.Error:
		return severityError
	case diag.Warning:
		return severityWarning
	}
	return severityInfo
}

// fileURI returns the URI of a file of the file set: a path, or a file
// of the standard library as "std/list/perm.gp", which is on disk only
// in a standard library directory.
func (w *workspace) fileURI(name string) string {
	if filepath.IsAbs(name) {
		return pathURI(name)
	}
	if strings.HasPrefix(name, module.StdPrefix) {
		return "" // embedded
	}
	return pathURI(name)
}

// location returns the location of a position: the token there, in the
// source that was checked.
func (w *workspace) location(pos syntax.Pos, enc string) (Location, bool) {
	f := w.fset.File(pos)
	if f == nil {
		return Location{}, false
	}
	uri := w.fileURI(f.Name())
	if uri == "" {
		return Location{}, false
	}
	off := f.Offset(pos)
	d := newDocument(uri, 0, string(f.Src()))
	end := tokenEnd(d.Text, off)
	return Location{URI: uri, Range: Range{d.Position(off, enc), d.Position(end, enc)}}, true
}

// tokenEnd returns the end of the token at off: a word, an operator, or
// a string; the rest of the line at a space.
func tokenEnd(src string, off int) int {
	if off >= len(src) {
		return off
	}
	isWord := func(c byte) bool {
		return c == '_' || c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= 0x80
	}
	isSpace := func(c byte) bool { return c == ' ' || c == '\t' || c == '\n' || c == '\r' }
	c := src[off]
	end := off + 1
	switch {
	case isWord(c):
		for end < len(src) && isWord(src[end]) {
			end++
		}
	case c == '"':
		for end < len(src) && src[end] != '"' && src[end] != '\n' {
			if src[end] == '\\' {
				end++
			}
			end++
		}
		end = min(end+1, len(src))
	case isSpace(c):
		end = off
		for end < len(src) && src[end] != '\n' && src[end] != '\r' {
			end++
		}
	default: // an operator of up to three characters
		for end < min(len(src), off+3) && strings.IndexByte("+-*/%&|^<>=!:.", src[end]) >= 0 && strings.IndexByte("+-*/%&|^<>=!:.", c) >= 0 {
			end++
		}
	}
	return end
}
