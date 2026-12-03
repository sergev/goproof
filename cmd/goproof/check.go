package main

import (
	"bytes"
	"flag"
	"fmt"
	"io"
	iofs "io/fs"
	"os"
	"path/filepath"
	"runtime/debug"
	"slices"
	"strings"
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

func check(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("check", flag.ContinueOnError)
	fs.SetOutput(stderr)
	var color diag.ColorMode
	fs.Var(&color, "color", "colorize diagnostics: auto, always, or never")
	useCache := fs.Bool("cache", true, "reuse the packages checked before, from $GOPROOFCACHE or the user cache directory")
	showStats := fs.Bool("stats", false, "print the time and memory of each package, and the slowest declarations")
	verbose := fs.Bool("v", false, "show what auto, simp, and omega tried when they fail")
	maxMem := defaultLimit()
	fs.Var(&maxMem, "maxmem", "fail a check whose heap exceeds this size: bytes, KiB, MiB, or GiB")
	timeout := fs.Duration("timeout", 0, "fail a declaration or directive that takes longer; 0 for no limit")
	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: goproof check [-color=auto|always|never] [-maxmem=size] [-timeout=duration] [-stats] [-v] [files, directories, or dir/...]")
		fs.PrintDefaults()
	}
	if err := fs.Parse(args); err != nil {
		return 2
	}
	paths := fs.Args()
	if len(paths) == 0 {
		paths = []string{"."}
	}
	fset := syntax.NewFileSet()
	diags := diag.NewList(fset)
	code := 0
	cacheDir := ""
	if *useCache {
		if d, err := cache.Dir(); err == nil {
			cacheDir = d
		}
	}
	// The collector works harder as the heap nears the limit.
	defer debug.SetMemoryLimit(debug.SetMemoryLimit(int64(maxMem)))
	guard := limit.New(int64(maxMem))
	guard.Timeout = *timeout
	var st *stats
	if *showStats {
		st = &stats{}
	}
	if err := checkPaths(fset, paths, checkOptions{cacheDir: cacheDir, guard: guard, stats: st, verbose: *verbose}, stdout, diags); err != nil {
		fmt.Fprintf(stderr, "goproof: %v\n", err)
		code = 1
	}
	useColor := false
	if f, ok := stderr.(*os.File); ok {
		useColor = diag.UseColor(color, f)
	} else {
		useColor = color == diag.ColorAlways
	}
	diags.Print(stderr, useColor)
	if st != nil {
		st.print(stderr, fset)
	}
	if diags.ErrorCount() > 0 {
		return 1
	}
	return code
}

// checkOptions are the settings of a check: the cache directory, or ""
// for none; the memory guard and the statistics, or nil; -v; and where to
// put the environment's records at the end, or nil.
type checkOptions struct {
	cacheDir string
	guard    *limit.Guard
	stats    *stats
	verbose  bool
	records  *[]kernel.Record
}

// checkPaths checks the packages that paths name: directories, trees as
// dir/..., or files, which form one package. The packages they import are
// checked first, in the same environment (spec §6.1). Only the packages
// named print the output of their directives.
func checkPaths(fset *syntax.FileSet, paths []string, opts checkOptions, stdout io.Writer, diags *diag.List) error {
	cacheDir, guard, st := opts.cacheDir, opts.guard, opts.stats
	var dirs, files []string
	for _, p := range paths {
		if tree, ok := strings.CutSuffix(p, "..."); ok {
			tree = filepath.Clean(strings.TrimSuffix(tree, "/"))
			if tree == "" {
				tree = "."
			}
			more, err := packageDirs(tree)
			if err != nil {
				return err
			}
			dirs = append(dirs, more...)
			continue
		}
		info, err := os.Stat(p)
		if err != nil {
			return err
		}
		if info.IsDir() {
			dirs = append(dirs, p)
		} else {
			files = append(files, p)
		}
	}
	start := "."
	if len(dirs) > 0 {
		start = dirs[0]
	} else if len(files) > 0 {
		start = filepath.Dir(files[0])
	}
	mod, err := module.FindModule(start)
	if err != nil {
		return err
	}
	l := &module.Loader{Fset: fset, Diags: diags, Module: mod, Std: stdFS(append(slices.Clone(dirs), files...))}
	named := map[*module.Package]bool{}
	for _, d := range dirs {
		if p := l.LoadDir(d); p != nil {
			named[p] = true
		}
	}
	if len(files) > 0 {
		if p := l.LoadFiles(files); p != nil {
			named[p] = true
		}
	}
	if diags.ErrorCount() > 0 {
		return nil
	}
	env := kernel.NewEnv()
	prelude, err := elab.LoadPrelude(fset, env)
	if err != nil {
		return err
	}
	var interrupt func() error // none without a guard, in tests
	var begin func()
	if guard != nil {
		interrupt, begin = guard.Check, guard.Begin
	}
	env.SetInterrupt(interrupt)
	checked := map[string]*elab.Package{}
	keys := map[string]string{}
	var timeDecl func(syntax.Pos, string, time.Duration)
	if st != nil {
		timeDecl = st.decl
	}
	checkPackage := func(p *module.Package) {
		imports := map[string]*elab.Package{}
		var importList []*elab.Package
		importKeys := map[string]string{}
		for _, imp := range p.Imports {
			imports[imp.Path] = checked[imp.Path]
			importList = append(importList, checked[imp.Path])
			importKeys[imp.Path] = keys[imp.Path]
		}
		out := io.Discard
		if named[p] {
			out = stdout
		}
		key := ""
		if cacheDir != "" && p.Path != "" {
			key = cache.Key(p.Path, sources(fset, p), importKeys)
			keys[p.Path] = key
			pkg, err := loadCached(env, prelude, importList, cacheDir, p.Path, key, out)
			if err != nil {
				// Elaborating again would run out of memory too.
				diags.Errorf(p.Files[0].Pos(), "%v", err)
				return
			}
			if pkg != nil {
				checked[p.Path] = pkg
				return
			}
		}
		var buf bytes.Buffer
		start, errs := len(env.Records()), diags.Len()
		pkg := elab.Check(fset, p.Files, env, &elab.Config{Path: p.Path, Universe: prelude, Imports: imports, Out: &buf, Interrupt: interrupt, Begin: begin, Time: timeDecl, Verbose: opts.verbose}, diags)
		out.Write(buf.Bytes())
		if pkg.Interrupted {
			pkg = nil // its importers see no package, as for one that failed to load
		}
		if p.Path != "" {
			checked[p.Path] = pkg
		}
		if key != "" && diags.Len() == errs {
			// A package with no diagnostics at all is cached.
			e := &cache.Entry{Key: key, Records: env.Records()[start:], View: pkg.View(), Output: buf.Bytes()}
			cache.Store(cacheDir, p.Path, e) // a failure only loses the cache
		}
	}
	for _, p := range l.Order() {
		start := time.Now()
		cached := cacheHits
		if guard != nil {
			guard.Reset()
		}
		checkPackage(p)
		if st != nil {
			ps := pkgStat{name: p.Dir, time: time.Since(start), cached: cacheHits > cached}
			if guard != nil {
				ps.peak = max(guard.Peak, guard.Heap())
			}
			st.pkgs = append(st.pkgs, ps)
		}
	}
	if opts.records != nil {
		*opts.records = env.Records()
	}
	return nil
}

// loadCached adds the package path from the cache to env (cache.Use),
// and writes the output of its directives to out.
func loadCached(env *kernel.Env, prelude *elab.Package, imports []*elab.Package, dir, path, key string, out io.Writer) (*elab.Package, error) {
	pkg, output, err := cache.Use(env, prelude, imports, dir, path, key)
	if pkg != nil {
		out.Write(output)
		cacheHits++
	}
	return pkg, err
}

// cacheHits counts the packages loaded from the cache, for tests.
var cacheHits int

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

// skipDir reports whether a walk skips the directory name below its
// root: testdata, as in Go, holds files that need not check or format.
func skipDir(name string) bool { return name == "testdata" }

// packageDirs returns the directories in the tree at root that hold .gp
// files, in order, but not the prelude or testdata directories.
func packageDirs(root string) ([]string, error) {
	var out []string
	err := filepath.WalkDir(root, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() {
			return nil
		}
		if p != root && skipDir(d.Name()) {
			return filepath.SkipDir
		}
		if abs, _ := filepath.Abs(p); d.Name() == "prelude" && module.StdRoot(filepath.Dir(abs)) == filepath.Dir(abs) {
			return filepath.SkipDir
		}
		if m, _ := filepath.Glob(filepath.Join(p, "*.gp")); len(m) > 0 {
			out = append(out, p)
		}
		return nil
	})
	return out, err
}

// stdFS returns the standard library to import from: the one on disk if
// a path lies in it, so that a change to it is seen; otherwise the one
// built into the checker.
func stdFS(paths []string) iofs.FS {
	for _, p := range paths {
		abs, err := filepath.Abs(p)
		if err != nil {
			continue
		}
		if root := module.StdRoot(abs); root != "" {
			return os.DirFS(root)
		}
	}
	return std.FS
}

// sourceFiles expands directories into the .gp files they contain, in
// order of their names; recursively if recursive is set.
func sourceFiles(paths []string, recursive bool) ([]string, error) {
	var files []string
	for _, path := range paths {
		info, err := os.Stat(path)
		if err != nil {
			return nil, err
		}
		if !info.IsDir() {
			files = append(files, path)
			continue
		}
		if !recursive {
			matches, err := filepath.Glob(filepath.Join(path, "*.gp"))
			if err != nil {
				return nil, err
			}
			slices.Sort(matches)
			files = append(files, matches...)
			continue
		}
		err = filepath.WalkDir(path, func(p string, d os.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if d.IsDir() && p != path && skipDir(d.Name()) {
				return filepath.SkipDir
			}
			if !d.IsDir() && strings.HasSuffix(p, ".gp") {
				files = append(files, p)
			}
			return nil
		})
		if err != nil {
			return nil, err
		}
	}
	return files, nil
}
