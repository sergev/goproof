package main

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"goproof/diag"
	"goproof/elab"
	gpformat "goproof/format"
	"goproof/kernel"
	"goproof/syntax"
)

// The documents whose examples are checked.
var documents = []string{
	"../../doc/Language_Specification.md",
	"../../doc/Tutorial.md",
	"../../doc/Terminology.md",
}

// A specBlock is a ```go block of a document, with the package
// clause added if it has none.
type specBlock struct {
	line   int    // of the opening fence
	mode   string // "", "fragment", "errors", or "continue"
	src    string
	offset int      // lines added before the block's first line
	parts  []string // the fenced blocks it is made of
}

var blockMode = regexp.MustCompile(`^<!-- (fragment|errors|continue) -->$`)

// specBlocks extracts the ```go blocks of a document. The comment
// on the line before a block gives its mode: a fragment is not checked,
// errors are matched against ERROR comments, and continue appends the
// block to the previous one.
func specBlocks(t *testing.T, doc string) []*specBlock {
	data, err := os.ReadFile(doc)
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(string(data), "\n")
	var blocks []*specBlock
	var last *specBlock
	for i := 0; i < len(lines); i++ {
		if strings.TrimSpace(lines[i]) != "```go" {
			continue
		}
		mode := ""
		if i > 0 {
			if m := blockMode.FindStringSubmatch(strings.TrimSpace(lines[i-1])); m != nil {
				mode = m[1]
			}
		}
		start := i
		var body []string
		for i++; i < len(lines) && strings.TrimSpace(lines[i]) != "```"; i++ {
			body = append(body, lines[i])
		}
		src := strings.Join(body, "\n") + "\n"
		if mode == "continue" {
			if last == nil {
				t.Fatalf("%s:%d: continue with no block before it", doc, start+1)
			}
			last.src += src
			last.parts = append(last.parts, src)
			continue
		}
		b := &specBlock{line: start + 1, mode: mode, src: src, parts: []string{src}}
		if !strings.HasPrefix(strings.TrimSpace(src), "package ") && !strings.Contains(src, "\npackage ") {
			b.src = "package spec\n\n" + src
			b.offset = 2
		}
		blocks = append(blocks, b)
		last = b
	}
	return blocks
}

// TestSpecification checks the examples of the documents. A block
// must be formatted, and check with no errors, and no warnings but about
// sorry. A block marked errors must have, on each line with an ERROR or
// WARNING comment, a matching diagnostic, and none on other lines.
func TestSpecification(t *testing.T) {
	pc := &preludeCache{}
	for _, doc := range documents {
		t.Run(filepath.Base(doc), func(t *testing.T) {
			if _, err := os.Stat(doc); err != nil {
				t.Skip(err)
			}
			checkDocument(t, doc, pc)
		})
	}
}

// preludeCache holds the prelude, loaded once: the first n records of env.
type preludeCache struct {
	env     *kernel.Env
	fset    *syntax.FileSet
	prelude *elab.Package
	n       int
}

// checkDocument checks the blocks of doc.
func checkDocument(t *testing.T, doc string, pc *preludeCache) {
	for _, b := range specBlocks(t, doc) {
		if b.mode == "fragment" {
			continue
		}
		where := fmt.Sprintf("%s:%d", doc, b.line)
		for _, p := range b.parts {
			src := "package spec\n\n" + p
			if out, err := gpformat.Source("spec.gp", []byte(src)); err == nil && string(out) != src {
				t.Errorf("%s: not formatted; want:\n%s", where, strings.TrimPrefix(string(out), "package spec\n\n"))
			}
		}
		var fset *syntax.FileSet
		list := (*diag.List)(nil)
		file := "spec.gp"
		if strings.Contains(b.src, "\nimport ") {
			// Imports need the loader.
			dir := t.TempDir()
			file = filepath.Join(dir, "spec.gp")
			os.WriteFile(filepath.Join(dir, "goproof.mod"), []byte("module example.com/spec\n"), 0o644)
			os.WriteFile(file, []byte(b.src), 0o644)
			fset = syntax.NewFileSet()
			list = diag.NewList(fset)
			if err := checkPaths(fset, []string{file}, checkOptions{}, io.Discard, list); err != nil {
				t.Errorf("%s: %v", where, err)
				continue
			}
		} else {
			if pc.env == nil {
				pc.fset = syntax.NewFileSet()
				pc.env = kernel.NewEnv()
				var err error
				if pc.prelude, err = elab.LoadPrelude(pc.fset, pc.env); err != nil {
					t.Fatal(err)
				}
				pc.n = len(pc.env.Records())
			}
			env, prelude := pc.env, pc.prelude
			env.Truncate(pc.n)
			fset = pc.fset.Clone()
			list = diag.NewList(fset)
			f, errs := syntax.ParseFile(fset, file, []byte(b.src))
			list.AddSyntax(errs)
			if len(errs) == 0 {
				elab.Check(fset, []*syntax.SourceFile{f}, env, &elab.Config{Path: "spec", Universe: prelude, Out: io.Discard}, list)
			}
		}
		// Marks by line of the block.
		want := map[int]expectation{}
		for i, line := range strings.Split(b.src, "\n") {
			if m := marker.FindStringSubmatch(line); m != nil {
				sev := diag.Error
				if m[1] == "WARNING" {
					sev = diag.Warning
				}
				want[i+1] = expectation{sev, regexp.MustCompile(m[2])}
			}
		}
		if b.mode != "errors" && len(want) > 0 {
			t.Errorf("%s: ERROR comments in a block not marked <!-- errors -->", where)
		}
		got := map[int][]*diag.Diagnostic{}
		for _, d := range list.Diagnostics() {
			if b.mode == "" && d.Severity == diag.Warning && strings.Contains(d.Msg, "sorry") {
				continue
			}
			line := fset.Position(d.Pos).Line
			got[line] = append(got[line], d)
		}
		mdLine := func(line int) int { return b.line + line - b.offset }
		for line, w := range want {
			found := false
			for _, d := range got[line] {
				found = found || d.Severity == w.severity && w.re.MatchString(d.Msg)
			}
			if !found {
				t.Errorf("%s:%d: no %s matching %q; got %s", doc, mdLine(line), w.severity, w.re, describe(got[line]))
			}
		}
		for line, ds := range got {
			if _, ok := want[line]; !ok || len(ds) > 1 {
				t.Errorf("%s:%d: unexpected %s", doc, mdLine(line), describe(ds))
			}
		}
	}
}
