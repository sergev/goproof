package main

import (
	"bytes"
	"flag"
	"fmt"
	"io"
	"os"

	gpformat "goproof/format"
)

// format implements goproof fmt, with the flags of gofmt.
func format(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("fmt", flag.ContinueOnError)
	fs.SetOutput(stderr)
	list := fs.Bool("l", false, "list files whose formatting differs")
	write := fs.Bool("w", false, "write the result to the source file instead of standard output")
	diff := fs.Bool("d", false, "display diffs instead of rewriting files")
	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: goproof fmt [-l] [-w] [-d] [files or directories]")
		fs.PrintDefaults()
	}
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() == 0 {
		if *write {
			fmt.Fprintln(stderr, "goproof fmt: cannot use -w with standard input")
			return 2
		}
		src, err := io.ReadAll(stdin)
		if err != nil {
			fmt.Fprintf(stderr, "goproof fmt: %v\n", err)
			return 1
		}
		return formatOne("<standard input>", src, false, *list, *diff, stdout, stderr)
	}
	files, err := sourceFiles(fs.Args(), true)
	if err != nil {
		fmt.Fprintf(stderr, "goproof fmt: %v\n", err)
		return 1
	}
	status := 0
	for _, name := range files {
		src, err := os.ReadFile(name)
		if err != nil {
			fmt.Fprintf(stderr, "goproof fmt: %v\n", err)
			status = 1
			continue
		}
		if s := formatOne(name, src, *write, *list, *diff, stdout, stderr); s != 0 {
			status = s
		}
	}
	return status
}

func formatOne(name string, src []byte, write, list, diff bool, stdout, stderr io.Writer) int {
	out, err := gpformat.Source(name, src)
	if err != nil {
		fmt.Fprintln(stderr, err)
		return 1
	}
	changed := !bytes.Equal(src, out)
	if list && changed {
		fmt.Fprintln(stdout, name)
	}
	if write && changed {
		info, err := os.Stat(name)
		if err != nil {
			fmt.Fprintf(stderr, "goproof fmt: %v\n", err)
			return 1
		}
		if err := os.WriteFile(name, out, info.Mode().Perm()); err != nil {
			fmt.Fprintf(stderr, "goproof fmt: %v\n", err)
			return 1
		}
	}
	if diff && changed {
		io.WriteString(stdout, unifiedDiff(name, src, out))
	}
	if !list && !write && !diff {
		stdout.Write(out)
	}
	return 0
}
