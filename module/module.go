// Package module loads the packages of a check: it finds the module of a
// directory, resolves import paths to packages of the module or of the
// standard library, and orders the packages by their imports (spec §6.1).
package module

import (
	"bufio"
	"bytes"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strings"

	"goproof/diag"
	"goproof/syntax"
)

// ModFile is the name of the file at the root of a module.
const ModFile = "goproof.mod"

// Module is a directory tree of packages, with an import path.
type Module struct {
	Path string // its import path, from goproof.mod
	Root string // the directory of goproof.mod
}

// ParseModFile returns the module path that a goproof.mod declares: one
// line "module <path>", with blank lines and // comments allowed.
func ParseModFile(src []byte) (string, error) {
	var mod string
	sc := bufio.NewScanner(bytes.NewReader(src))
	for n := 1; sc.Scan(); n++ {
		line := sc.Text()
		if i := strings.Index(line, "//"); i >= 0 {
			line = line[:i]
		}
		f := strings.Fields(line)
		switch {
		case len(f) == 0:
		case len(f) == 2 && f[0] == "module" && mod == "":
			mod = strings.Trim(f[1], `"`)
			if !validPath(mod) || strings.HasPrefix(mod, "std/") || mod == "std" {
				return "", fmt.Errorf("line %d: invalid module path %q", n, mod)
			}
		default:
			return "", fmt.Errorf("line %d: expected module <path>", n)
		}
	}
	if mod == "" {
		return "", errors.New("no module line")
	}
	return mod, nil
}

func validPath(p string) bool {
	return p != "" && !strings.HasPrefix(p, "/") && !strings.HasSuffix(p, "/") && path.Clean(p) == p && !strings.Contains(p, "..")
}

// FindModule returns the module that contains dir: that of the nearest
// goproof.mod in dir or above it, or nil if there is none.
func FindModule(dir string) (*Module, error) {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return nil, err
	}
	for d := abs; ; d = filepath.Dir(d) {
		src, err := os.ReadFile(filepath.Join(d, ModFile))
		if err == nil {
			p, err := ParseModFile(src)
			if err != nil {
				return nil, fmt.Errorf("%s: %v", filepath.Join(d, ModFile), err)
			}
			return &Module{Path: p, Root: d}, nil
		}
		if !errors.Is(err, fs.ErrNotExist) {
			return nil, err
		}
		if filepath.Dir(d) == d {
			return nil, nil
		}
	}
}

// Package is a loaded package.
type Package struct {
	Path    string // its import path
	Dir     string // its directory, or for the standard library, "std/<name>"
	Files   []*syntax.SourceFile
	Imports []Import // in the order of the files, each path once
}

// Import is an import of a package.
type Import struct {
	Path string
	Pos  syntax.Pos // of the path, in the first file that imports it
}

// Loader loads packages and those they import.
type Loader struct {
	Fset   *syntax.FileSet
	Diags  *diag.List
	Module *Module // nil outside a module: only the standard library is importable
	Std    fs.FS   // the standard library, a directory per package
	// Overlay holds the contents of files by absolute path, read instead
	// of the files on disk: the open documents of an editor. A file in
	// it need not exist on disk.
	Overlay map[string][]byte
	// StdDir is the directory of Std if it is on disk, or "": the
	// overlay applies to the standard library only there.
	StdDir string

	pkgs  map[string]*Package
	state map[string]int // 1 while its imports load, 2 once ordered
	stack []string       // the packages whose imports are loading
	order []*Package
}

// StdPrefix starts the import paths of the standard library.
const StdPrefix = "std/"

// ImportPath returns the import path of the package in dir: in the
// module, the module path and dir relative to the root; in a standard
// library directory on disk, as std/nat, "std/nat". Otherwise it is "",
// and the package name serves (§8.9).
func (l *Loader) ImportPath(dir string) string {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return ""
	}
	if l.Module != nil {
		if rel, err := filepath.Rel(l.Module.Root, abs); err == nil && !strings.HasPrefix(rel, "..") {
			if rel == "." {
				return l.Module.Path
			}
			return l.Module.Path + "/" + filepath.ToSlash(rel)
		}
	}
	if root := StdRoot(abs); root != "" {
		rel, _ := filepath.Rel(root, abs)
		return StdPrefix + filepath.ToSlash(rel)
	}
	return ""
}

// StdRoot returns the standard library directory that contains dir, a
// directory "std" with a subdirectory "prelude", or "".
func StdRoot(dir string) string {
	for d := dir; ; d = filepath.Dir(d) {
		if filepath.Base(d) == "std" {
			if info, err := os.Stat(filepath.Join(d, "prelude")); err == nil && info.IsDir() {
				return d
			}
		}
		if filepath.Dir(d) == d {
			return ""
		}
	}
}

func (l *Loader) init() {
	if l.pkgs == nil {
		l.pkgs = map[string]*Package{}
		l.state = map[string]int{}
	}
}

// LoadDir loads the package in dir, and what it imports. It returns the
// package, or nil after reporting why not.
func (l *Loader) LoadDir(dir string) *Package {
	l.init()
	ip := l.ImportPath(dir)
	key := ip
	if key == "" {
		abs, _ := filepath.Abs(dir)
		key = "dir:" + abs
	}
	if p := l.pkgs[key]; p != nil {
		return p
	}
	names := l.glob(dir)
	if len(names) == 0 {
		l.Diags.Errorf(syntax.NoPos, "no Goproof files in %s", dir)
		return nil
	}
	p := &Package{Path: ip, Dir: dir}
	for _, name := range names {
		src, err := l.readFile(name)
		if err != nil {
			l.Diags.Errorf(syntax.NoPos, "%v", err)
			return nil
		}
		l.parse(p, name, src)
	}
	return l.finish(key, p)
}

// LoadFiles loads the files named as one package, without an import
// path, and what they import.
func (l *Loader) LoadFiles(names []string) *Package {
	l.init()
	p := &Package{Dir: "."}
	for _, name := range names {
		src, err := l.readFile(name)
		if err != nil {
			l.Diags.Errorf(syntax.NoPos, "%v", err)
			return nil
		}
		l.parse(p, name, src)
	}
	return l.finish("files:"+strings.Join(names, ","), p)
}

// readFile reads a file, from the overlay if it is there.
func (l *Loader) readFile(name string) ([]byte, error) {
	if l.Overlay != nil {
		if abs, err := filepath.Abs(name); err == nil {
			if src, ok := l.Overlay[abs]; ok {
				return src, nil
			}
		}
	}
	return os.ReadFile(name)
}

// glob returns the .gp files of dir, on disk or in the overlay, sorted.
func (l *Loader) glob(dir string) []string {
	names, _ := filepath.Glob(filepath.Join(dir, "*.gp"))
	if len(l.Overlay) > 0 {
		abs, err := filepath.Abs(dir)
		if err == nil {
			for name := range l.Overlay {
				if filepath.Dir(name) == abs && filepath.Ext(name) == ".gp" {
					rel := filepath.Join(dir, filepath.Base(name))
					if !slices.Contains(names, rel) {
						names = append(names, rel)
					}
				}
			}
		}
	}
	slices.Sort(names)
	return names
}

func (l *Loader) parse(p *Package, name string, src []byte) {
	f, errs := syntax.ParseFile(l.Fset, name, src)
	l.Diags.AddSyntax(errs)
	p.Files = append(p.Files, f)
	for _, d := range f.Imports {
		for _, s := range d.Specs {
			if !slices.ContainsFunc(p.Imports, func(i Import) bool { return i.Path == s.Path }) {
				p.Imports = append(p.Imports, Import{s.Path, s.PathPos})
			}
		}
	}
}

// finish loads the imports of p, then orders p after them.
func (l *Loader) finish(key string, p *Package) *Package {
	l.pkgs[key] = p
	l.state[key] = 1
	l.stack = append(l.stack, key)
	for _, imp := range p.Imports {
		l.load(imp, p)
	}
	l.stack = l.stack[:len(l.stack)-1]
	l.state[key] = 2
	l.order = append(l.order, p)
	return p
}

// load loads the package of the import imp, by p.
func (l *Loader) load(imp Import, by *Package) {
	switch l.state[imp.Path] {
	case 1:
		l.Diags.Errorf(imp.Pos, "import cycle: %s", l.cycle(imp.Path, by))
		return
	case 2:
		return
	}
	if imp.Path == StdPrefix+"prelude" {
		l.Diags.Errorf(imp.Pos, "cannot import %s: every package sees it (§6.13)", imp.Path)
		return
	}
	if !validPath(imp.Path) {
		l.Diags.Errorf(imp.Pos, "invalid import path %q", imp.Path)
		return
	}
	p := &Package{Path: imp.Path}
	switch {
	case strings.HasPrefix(imp.Path, StdPrefix):
		dir := strings.TrimPrefix(imp.Path, StdPrefix)
		var names []string
		read := func(name string) ([]byte, error) { return fs.ReadFile(l.Std, name) }
		if l.StdDir != "" {
			for _, name := range l.glob(filepath.Join(l.StdDir, filepath.FromSlash(dir))) {
				rel, _ := filepath.Rel(l.StdDir, name)
				names = append(names, filepath.ToSlash(rel))
			}
			read = func(name string) ([]byte, error) {
				return l.readFile(filepath.Join(l.StdDir, filepath.FromSlash(name)))
			}
		} else {
			names, _ = fs.Glob(l.Std, path.Join(dir, "*.gp"))
			slices.Sort(names)
		}
		if len(names) == 0 {
			l.Diags.Errorf(imp.Pos, "cannot find package %q in the standard library", imp.Path)
			return
		}
		p.Dir = imp.Path
		for _, name := range names {
			src, err := read(name)
			if err != nil {
				l.Diags.Errorf(imp.Pos, "%v", err)
				return
			}
			l.parse(p, StdPrefix+name, src)
		}
	case l.Module != nil && (imp.Path == l.Module.Path || strings.HasPrefix(imp.Path, l.Module.Path+"/")):
		rel := strings.TrimPrefix(strings.TrimPrefix(imp.Path, l.Module.Path), "/")
		dir := filepath.Join(l.Module.Root, filepath.FromSlash(rel))
		names := l.glob(dir)
		if len(names) == 0 {
			l.Diags.Errorf(imp.Pos, "cannot find package %q: no Goproof files in %s", imp.Path, dir)
			return
		}
		p.Dir = dir
		for _, name := range names {
			src, err := l.readFile(name)
			if err != nil {
				l.Diags.Errorf(imp.Pos, "%v", err)
				return
			}
			l.parse(p, name, src)
		}
	default:
		if l.Module == nil {
			l.Diags.Errorf(imp.Pos, "cannot find package %q: outside a module, only the standard library can be imported", imp.Path)
		} else {
			l.Diags.Errorf(imp.Pos, "cannot find package %q: it is not in the standard library or in module %s", imp.Path, l.Module.Path)
		}
		return
	}
	l.finish(imp.Path, p)
}

// cycle describes the import cycle that importing target from by closes.
func (l *Loader) cycle(target string, by *Package) string {
	i := slices.Index(l.stack, target)
	if i < 0 {
		return by.Path + " imports " + target
	}
	return strings.Join(append(slices.Clone(l.stack[i:]), target), " imports ")
}

// Order returns the packages loaded so far, each after those it imports.
func (l *Loader) Order() []*Package { return l.order }

// Package returns the package of an import path, if loaded.
func (l *Loader) Package(path string) *Package { return l.pkgs[path] }
