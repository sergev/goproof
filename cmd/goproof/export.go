package main

import (
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime/debug"

	"goproof/cache"
	"goproof/diag"
	"goproof/export"
	"goproof/kernel"
	"goproof/limit"
	"goproof/syntax"
)

// exportCmd checks packages as check does, then writes the kernel's
// records, prelude and imports included, as an export (doc/Export.md).
func exportCmd(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("export", flag.ContinueOnError)
	fs.SetOutput(stderr)
	out := fs.String("o", "", "write the export to this file instead of standard output")
	var color diag.ColorMode
	fs.Var(&color, "color", "colorize diagnostics: auto, always, or never")
	useCache := fs.Bool("cache", true, "reuse the packages checked before, from $GOPROOFCACHE or the user cache directory")
	maxMem := defaultLimit()
	fs.Var(&maxMem, "maxmem", "fail a check whose heap exceeds this size: bytes, KiB, MiB, or GiB")
	timeout := fs.Duration("timeout", 0, "fail a declaration or directive that takes longer; 0 for no limit")
	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: goproof export [-o file] [-cache=false] [-color=auto|always|never] [-maxmem=size] [-timeout=duration] [files, directories, or dir/...]")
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
	cacheDir := ""
	if *useCache {
		if d, err := cache.Dir(); err == nil {
			cacheDir = d
		}
	}
	defer debug.SetMemoryLimit(debug.SetMemoryLimit(int64(maxMem)))
	guard := limit.New(int64(maxMem))
	guard.Timeout = *timeout
	var recs []kernel.Record
	// Directives print nowhere: the export may go to standard output.
	err := checkPaths(fset, paths, checkOptions{cacheDir: cacheDir, guard: guard, records: &recs}, io.Discard, diags)
	useColor := color == diag.ColorAlways
	if f, ok := stderr.(*os.File); ok {
		useColor = diag.UseColor(color, f)
	}
	diags.Print(stderr, useColor)
	if err != nil {
		fmt.Fprintf(stderr, "goproof: %v\n", err)
		return 1
	}
	if diags.ErrorCount() > 0 {
		fmt.Fprintln(stderr, "goproof: nothing exported")
		return 1
	}
	if *out == "" {
		if err := export.Write(stdout, recs); err != nil {
			fmt.Fprintf(stderr, "goproof: %v\n", err)
			return 1
		}
		return 0
	}
	if err := writeFile(*out, recs); err != nil {
		fmt.Fprintf(stderr, "goproof: %v\n", err)
		return 1
	}
	return 0
}

// writeFile writes an export to a temporary file, renamed into place, so
// that a failure leaves no partial file.
func writeFile(name string, recs []kernel.Record) error {
	f, err := os.CreateTemp(filepath.Dir(name), ".gpx-*")
	if err != nil {
		return err
	}
	defer os.Remove(f.Name()) // fails once renamed
	if err := export.Write(f, recs); err != nil {
		f.Close()
		return err
	}
	if err := f.Chmod(0o644); err != nil {
		f.Close()
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	return os.Rename(f.Name(), name)
}
