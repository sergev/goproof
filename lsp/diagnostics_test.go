package lsp

import (
	"encoding/json"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"runtime/debug"
	"strconv"
	"strings"
	"testing"
	"time"
)

// diagnostics waits for the next diagnostics published for uri.
func (c *client) diagnostics(uri string) []Diagnostic {
	c.t.Helper()
	match := func(m message) ([]Diagnostic, bool) {
		if m.Method != "textDocument/publishDiagnostics" {
			return nil, false
		}
		var p struct {
			URI         string       `json:"uri"`
			Diagnostics []Diagnostic `json:"diagnostics"`
		}
		if err := json.Unmarshal(m.Params, &p); err != nil {
			c.t.Fatalf("bad diagnostics: %s", m.Params)
		}
		return p.Diagnostics, p.URI == uri
	}
	for i, m := range c.saved {
		if ds, ok := match(m); ok {
			c.saved = append(c.saved[:i], c.saved[i+1:]...)
			return ds
		}
	}
	for {
		m := c.read()
		if ds, ok := match(m); ok {
			return ds
		}
		c.saved = append(c.saved, m)
	}
}

func (c *client) open(path, text string) string {
	c.t.Helper()
	uri := pathURI(path)
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{"uri": uri, "languageId": "goproof", "version": 1, "text": text}})
	return uri
}

func (c *client) change(uri string, version int, text string) {
	c.t.Helper()
	c.notify("textDocument/didChange", map[string]any{
		"textDocument":   map[string]any{"uri": uri, "version": version},
		"contentChanges": []any{map[string]any{"text": text}},
	})
}

// writeModule writes the files of a module into a temporary directory.
func writeModule(t *testing.T, files map[string]string) string {
	t.Helper()
	root := t.TempDir()
	for name, text := range files {
		p := filepath.Join(root, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return root
}

func messages(ds []Diagnostic) string {
	var b strings.Builder
	for _, d := range ds {
		b.WriteString(strconv.Itoa(d.Range.Start.Line+1) + ": " + d.Message + "\n")
	}
	return b.String()
}

func TestDiagnostics(t *testing.T) {
	root := writeModule(t, map[string]string{
		"goproof.mod": "module example.com/t\n",
		"a/a.gp":      "package a\n\nimport \"example.com/t/b\"\n\ntheorem T() b.Two() == 2 { rfl }\n",
		"a/other.gp":  "package a\n\ntheorem U() 1 + 1 == 2 { rfl }\n",
		"b/b.gp":      "package b\n\nfunc Two() Nat { 2 }\n",
	})
	c := newClient(t, Options{})
	c.initialize()
	aPath := filepath.Join(root, "a", "a.gp")
	src, _ := os.ReadFile(aPath)
	a := c.open(aPath, string(src))
	if ds := c.diagnostics(a); len(ds) != 0 {
		t.Errorf("diagnostics of a correct file:\n%s", messages(ds))
	}
	// An error, as typed: its range is the token.
	broken := strings.Replace(string(src), "rfl", "rfll", 1)
	c.change(a, 2, broken)
	ds := c.diagnostics(a)
	if len(ds) != 1 || !strings.Contains(ds[0].Message, "rfll") || ds[0].Severity != severityError {
		t.Fatalf("diagnostics of an unknown tactic:\n%s", messages(ds))
	}
	col := strings.Index(broken, "rfll") - strings.LastIndex(broken[:strings.Index(broken, "rfll")], "\n") - 1
	if r := ds[0].Range; r.Start != (Position{4, col}) || r.End != (Position{4, col + 4}) {
		t.Errorf("range of the error: %+v", r)
	}
	// The fix clears it.
	c.change(a, 3, string(src))
	if ds := c.diagnostics(a); len(ds) != 0 {
		t.Errorf("diagnostics after the fix:\n%s", messages(ds))
	}
	// An edit of the imported package, unsaved, breaks the importer.
	bPath := filepath.Join(root, "b", "b.gp")
	b := c.open(bPath, "package b\n\nfunc Two() Nat { 2 }\n")
	if ds := c.diagnostics(b); len(ds) != 0 {
		t.Errorf("diagnostics of b:\n%s", messages(ds))
	}
	c.change(b, 2, "package b\n\nfunc Two() Nat { 3 }\n")
	if ds := c.diagnostics(b); len(ds) != 0 {
		t.Errorf("diagnostics of b after the edit:\n%s", messages(ds))
	}
	if ds := c.diagnostics(a); len(ds) != 1 || ds[0].Range.Start.Line != 4 {
		t.Errorf("diagnostics of a after an edit of b:\n%s", messages(ds))
	}
	// An error in another file of the package, not open, is published
	// for it.
	c.change(b, 3, "package b\n\nfunc Two() Nat { 2 }\n")
	if ds := c.diagnostics(b); len(ds) != 0 {
		t.Errorf("diagnostics of b after the edit back:\n%s", messages(ds))
	}
	if ds := c.diagnostics(a); len(ds) != 0 {
		t.Errorf("diagnostics of a after the edit back:\n%s", messages(ds))
	}
	other := filepath.Join(root, "a", "other.gp")
	if err := os.WriteFile(other, []byte("package a\n\ntheorem U() 1 + 1 == 3 { rfl }\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	c.notify("workspace/didChangeWatchedFiles", map[string]any{"changes": []any{map[string]any{"uri": pathURI(other), "type": 2}}})
	if ds := c.diagnostics(pathURI(other)); len(ds) != 1 || ds[0].Range.Start.Line != 2 {
		t.Errorf("diagnostics of a file changed on disk:\n%s", messages(ds))
	}
	c.request("shutdown", nil)
	c.exit()
}

func TestSyntaxErrorDiagnostics(t *testing.T) {
	root := writeModule(t, map[string]string{"goproof.mod": "module example.com/t\n"})
	c := newClient(t, Options{})
	c.initialize()
	uri := c.open(filepath.Join(root, "p", "p.gp"), "package p\n\ntheorem T() 1 == 1 { rfl \n")
	ds := c.diagnostics(uri)
	if len(ds) == 0 || ds[0].Severity != severityError {
		t.Errorf("diagnostics of a syntax error:\n%s", messages(ds))
	}
	c.request("shutdown", nil)
	c.exit()
}

func TestTimeLimit(t *testing.T) {
	root := writeModule(t, map[string]string{"goproof.mod": "module example.com/t\n"})
	c := newClient(t, Options{Timeout: 500 * time.Millisecond})
	c.initialize()
	uri := c.open(filepath.Join(root, "p", "p.gp"), `package p

func count(n Nat) Nat {
	switch n {
	case 0:     0
	case k + 1: count(k)
	}
}

#eval count(1000000000)
`)
	ds := c.diagnostics(uri)
	if len(ds) != 1 || !strings.Contains(ds[0].Message, "time limit exceeded") || ds[0].Range.Start.Line != 9 {
		t.Errorf("diagnostics of a long reduction:\n%s", messages(ds))
	}
	c.request("shutdown", nil)
	c.exit()
}

// TestCancel checks that an edit cancels a long check: the result is
// that of the last edit, well before the time limit.
func TestCancel(t *testing.T) {
	root := writeModule(t, map[string]string{"goproof.mod": "module example.com/t\n"})
	c := newClient(t, Options{Timeout: time.Minute})
	c.initialize()
	slow := "package p\n\nfunc count(n Nat) Nat {\n\tswitch n {\n\tcase 0:     0\n\tcase k + 1: count(k)\n\t}\n}\n\n#eval count(1000000000)\n"
	uri := c.open(filepath.Join(root, "p", "p.gp"), slow)
	time.Sleep(300 * time.Millisecond) // the check has started
	start := time.Now()
	c.change(uri, 2, "package p\n\ntheorem T() 1 == 2 { rfl }\n")
	ds := c.diagnostics(uri)
	if len(ds) != 1 || ds[0].Range.Start.Line != 2 {
		t.Errorf("diagnostics after the edit:\n%s", messages(ds))
	}
	if d := time.Since(start); d > 20*time.Second {
		t.Errorf("the edit took %v to check", d)
	}
	c.request("shutdown", nil)
	c.exit()
}

var marker = regexp.MustCompile(`// (ERROR|WARNING|NOTE) "(.*)"`)

// TestErrorFiles opens each file of examples/testdata/errors in a
// server, and matches its diagnostics against the marks, as
// cmd/goproof's TestErrorCheck does with goproof check.
func TestErrorFiles(t *testing.T) {
	names, err := filepath.Glob("../examples/testdata/errors/*.gp")
	if err != nil || len(names) == 0 {
		t.Fatal(names, err)
	}
	for _, name := range names {
		t.Run(filepath.Base(name), func(t *testing.T) {
			src, err := os.ReadFile(name)
			if err != nil {
				t.Fatal(err)
			}
			path, _ := filepath.Abs(name)
			opts := Options{}
			first, _, _ := strings.Cut(string(src), "\n")
			for _, f := range strings.Fields(strings.TrimPrefix(first, "// errorcheck")) {
				if v, ok := strings.CutPrefix(f, "-maxmem="); ok {
					n, _ := strconv.Atoi(strings.TrimSuffix(v, "MiB"))
					opts.MaxMem = int64(n) << 20
					runtime.GC()
					defer debug.SetMemoryLimit(debug.SetMemoryLimit(opts.MaxMem))
				} else if v, ok := strings.CutPrefix(f, "-timeout="); ok {
					opts.Timeout, _ = time.ParseDuration(v)
				}
			}
			c := newClient(t, opts)
			c.initialize()
			ds := c.diagnostics(c.open(path, string(src)))
			want := map[int][2]string{} // line: severity, regexp
			for n, line := range strings.Split(string(src), "\n") {
				if m := marker.FindStringSubmatch(line); m != nil {
					want[n+1] = [2]string{m[1], m[2]}
				}
			}
			got := map[int][]Diagnostic{}
			for _, d := range ds {
				got[d.Range.Start.Line+1] = append(got[d.Range.Start.Line+1], d)
			}
			sev := map[string]int{"ERROR": severityError, "WARNING": severityWarning, "NOTE": severityInfo}
			for line, w := range want {
				re := regexp.MustCompile(w[1])
				found := false
				for _, d := range got[line] {
					found = found || d.Severity == sev[w[0]] && re.MatchString(d.Message)
				}
				if !found {
					t.Errorf("%d: no %s matching %q; got:\n%s", line, w[0], w[1], messages(got[line]))
				}
			}
			for line, list := range got {
				if _, ok := want[line]; !ok {
					t.Errorf("%d: unexpected:\n%s", line, messages(list))
				}
			}
			c.request("shutdown", nil)
			c.exit()
		})
	}
}
