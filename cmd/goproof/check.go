package main

import (
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"goproof/diag"
	"goproof/elab"
	"goproof/kernel"
	"goproof/syntax"
)

func check(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("check", flag.ContinueOnError)
	fs.SetOutput(stderr)
	var color diag.ColorMode
	fs.Var(&color, "color", "colorize diagnostics: auto, always, or never")
	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: goproof check [-color=auto|always|never] [files or directories]")
		fs.PrintDefaults()
	}
	if err := fs.Parse(args); err != nil {
		return 2
	}
	paths := fs.Args()
	if len(paths) == 0 {
		paths = []string{"."}
	}
	type pkg struct {
		path  string // its import path, or "" for its name
		files []string
	}
	var pkgs []pkg
	var loose []string // files named on the command line: one package
	for _, path := range paths {
		files, err := sourceFiles([]string{path}, false)
		if err != nil {
			fmt.Fprintf(stderr, "goproof: %v\n", err)
			return 1
		}
		if info, _ := os.Stat(path); info != nil && info.IsDir() {
			pkgs = append(pkgs, pkg{importPath(path), files})
		} else {
			loose = append(loose, files...)
		}
	}
	if len(loose) > 0 {
		pkgs = append(pkgs, pkg{"", loose})
	}
	fset := syntax.NewFileSet()
	diags := diag.NewList(fset)
	for _, p := range pkgs {
		checkPackage(fset, p.path, p.files, stdout, diags)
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
	return 0
}

// checkPackage checks the files of one package, and reports to diags. The
// package is elaborated only if it parses without errors. Directives
// print to stdout.
func checkPackage(fset *syntax.FileSet, importPath string, paths []string, stdout io.Writer, diags *diag.List) {
	var files []*syntax.SourceFile
	errors := diags.ErrorCount()
	for _, name := range paths {
		f, err := syntax.ReadFile(fset, name)
		if err != nil {
			diags.Errorf(syntax.NoPos, "%v", err)
			continue
		}
		sf, errs := syntax.Parse(f)
		diags.AddSyntax(errs)
		files = append(files, sf)
	}
	if diags.ErrorCount() > errors || len(files) == 0 {
		return
	}
	env := kernel.NewEnv()
	prelude, err := elab.LoadPrelude(fset, env)
	if err != nil {
		diags.Errorf(syntax.NoPos, "%v", err)
		return
	}
	elab.Check(fset, files, env, &elab.Config{Path: importPath, Universe: prelude, Out: stdout}, diags)
}

// importPath returns the import path of the package in the directory
// dir: for a directory of the standard library, its path from std/ on, as
// "std/nat"; otherwise "", and the package name serves.
func importPath(dir string) string {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return ""
	}
	parts := strings.Split(filepath.ToSlash(abs), "/")
	for i := len(parts) - 1; i >= 0; i-- {
		if parts[i] == "std" && i < len(parts)-1 {
			return strings.Join(parts[i:], "/")
		}
	}
	return ""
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
