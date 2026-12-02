package main

import (
	"flag"
	"fmt"
	"io"
	iofs "io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"goproof/diag"
	"goproof/elab"
	"goproof/kernel"
	"goproof/module"
	"goproof/std"
	"goproof/syntax"
)

func check(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("check", flag.ContinueOnError)
	fs.SetOutput(stderr)
	var color diag.ColorMode
	fs.Var(&color, "color", "colorize diagnostics: auto, always, or never")
	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: goproof check [-color=auto|always|never] [files, directories, or dir/...]")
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
	if err := checkPaths(fset, paths, stdout, diags); err != nil {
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
	if diags.ErrorCount() > 0 {
		return 1
	}
	return code
}

// checkPaths checks the packages that paths name: directories, trees as
// dir/..., or files, which form one package. The packages they import are
// checked first, in the same environment (spec §6.1). Only the packages
// named print the output of their directives.
func checkPaths(fset *syntax.FileSet, paths []string, stdout io.Writer, diags *diag.List) error {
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
	checked := map[string]*elab.Package{}
	for _, p := range l.Order() {
		imports := map[string]*elab.Package{}
		for _, imp := range p.Imports {
			imports[imp.Path] = checked[imp.Path]
		}
		conf := &elab.Config{Path: p.Path, Universe: prelude, Imports: imports}
		if named[p] {
			conf.Out = stdout
		}
		pkg := elab.Check(fset, p.Files, env, conf, diags)
		if p.Path != "" {
			checked[p.Path] = pkg
		}
	}
	return nil
}

// packageDirs returns the directories in the tree at root that hold .gp
// files, in order, but not the prelude, which every package sees.
func packageDirs(root string) ([]string, error) {
	var out []string
	err := filepath.WalkDir(root, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() {
			return nil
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
