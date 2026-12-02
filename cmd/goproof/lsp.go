package main

import (
	"flag"
	"fmt"
	"io"
	"os"
	"runtime/debug"
	"time"

	"goproof/cache"
	"goproof/lsp"
)

// serve runs the language server on stdin and stdout (doc/Editor.md).
func serve(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("lsp", flag.ContinueOnError)
	fs.SetOutput(stderr)
	maxMem := defaultLimit()
	fs.Var(&maxMem, "maxmem", "fail a check whose heap exceeds this size: bytes, KiB, MiB, or GiB")
	timeout := fs.Duration("timeout", 10*time.Second, "fail a declaration or directive that takes longer")
	logFile := fs.String("log", "", "write a log of messages and checks to this file")
	useCache := fs.Bool("cache", true, "reuse the packages checked before, from $GOPROOFCACHE or the user cache directory")
	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: goproof lsp [-cache=false] [-log=file] [-maxmem=size] [-timeout=duration]")
		fs.PrintDefaults()
	}
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() > 0 {
		fs.Usage()
		return 2
	}
	opts := lsp.Options{MaxMem: int64(maxMem), Timeout: *timeout, Version: version()}
	if *useCache {
		if d, err := cache.Dir(); err == nil {
			opts.CacheDir = d
		}
	}
	if *logFile != "" {
		f, err := os.OpenFile(*logFile, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
		if err != nil {
			fmt.Fprintf(stderr, "goproof: %v\n", err)
			return 1
		}
		defer f.Close()
		opts.Log = f
	}
	defer debug.SetMemoryLimit(debug.SetMemoryLimit(int64(maxMem)))
	return lsp.NewServer(stdin, stdout, opts).Run()
}

// version is the module version the binary was built from, if known.
func version() string {
	if bi, ok := debug.ReadBuildInfo(); ok && bi.Main.Version != "" {
		return bi.Main.Version
	}
	return "devel"
}
