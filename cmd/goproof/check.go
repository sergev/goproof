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
	var pkgs [][]string // the files of each package
	var loose []string  // files named on the command line: one package
	for _, path := range paths {
		files, err := sourceFiles([]string{path}, false)
		if err != nil {
			fmt.Fprintf(stderr, "goproof: %v\n", err)
			return 1
		}
		if info, _ := os.Stat(path); info != nil && info.IsDir() {
			pkgs = append(pkgs, files)
		} else {
			loose = append(loose, files...)
		}
	}
	if len(loose) > 0 {
		pkgs = append(pkgs, loose)
	}
	fset := syntax.NewFileSet()
	diags := diag.NewList(fset)
	for _, files := range pkgs {
		checkPackage(fset, files, stdout, diags)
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
func checkPackage(fset *syntax.FileSet, paths []string, stdout io.Writer, diags *diag.List) {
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
	elab.Check(fset, files, env, &elab.Config{Universe: prelude, Out: stdout}, diags)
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
