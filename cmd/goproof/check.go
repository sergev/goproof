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
	files, err := sourceFiles(paths, false)
	if err != nil {
		fmt.Fprintf(stderr, "goproof: %v\n", err)
		return 1
	}
	fset := syntax.NewFileSet()
	diags := checkFiles(fset, files)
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

// checkFiles checks source files, and returns their diagnostics. For now,
// it lexes and parses them.
func checkFiles(fset *syntax.FileSet, files []string) *diag.List {
	diags := diag.NewList(fset)
	for _, name := range files {
		f, err := syntax.ReadFile(fset, name)
		if err != nil {
			diags.Errorf(syntax.NoPos, "%v", err)
			continue
		}
		_, errs := syntax.Parse(f)
		diags.AddSyntax(errs)
	}
	return diags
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
