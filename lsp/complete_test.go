package lsp

import (
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"goproof/limit"
)

func TestFormatting(t *testing.T) {
	root := writeModule(t, map[string]string{"goproof.mod": "module example.com/t\n"})
	c := newClient(t, Options{})
	c.initialize()
	format := func(uri string) json.RawMessage {
		t.Helper()
		m := c.request("textDocument/formatting", map[string]any{"textDocument": map[string]any{"uri": uri}, "options": map[string]any{"tabSize": 4, "insertSpaces": false}})
		if m.Error != nil {
			t.Fatalf("formatting: %v", m.Error)
		}
		return m.Result
	}
	uri := c.open(filepath.Join(root, "p", "p.gp"), "package p\n\nfunc  F() Nat {1}\n")
	var edits []struct {
		Range   Range
		NewText string
	}
	json.Unmarshal(format(uri), &edits)
	if len(edits) != 1 || edits[0].NewText != "package p\n\nfunc F() Nat { 1 }\n" || edits[0].Range != (Range{Position{0, 0}, Position{3, 0}}) {
		t.Errorf("edits of a misformatted file: %+v", edits)
	}
	c.change(uri, 2, "package p\n\nfunc F() Nat { 1 }\n")
	if r := string(format(uri)); r != "[]" {
		t.Errorf("edits of a formatted file: %s", r)
	}
	c.change(uri, 3, "package p\n\nfunc F() Nat { 1 \n")
	if r := string(format(uri)); r != "null" {
		t.Errorf("edits of a file with a syntax error: %s", r)
	}
	c.request("shutdown", nil)
	c.exit()
}

func TestCompletion(t *testing.T) {
	text := `package p

import (
	"std/list"
	"std/nat"
)

func Twice(n Nat) Nat { n + n }

theorem T(xs List[Nat], h xs.Length() > 0) nat.Dvd(1, xs.Length()) {
	exact nat.OneDvd(xs.Length())
}
`
	root := writeModule(t, map[string]string{"goproof.mod": "module example.com/t\n"})
	c := newClient(t, Options{})
	c.initialize()
	path := filepath.Join(root, "p", "p.gp")
	uri := c.open(path, text)
	if ds := c.diagnostics(uri); len(ds) != 0 {
		t.Fatalf("diagnostics:\n%s", messages(ds))
	}
	complete := func(text string, at int) []completionItem {
		t.Helper()
		m := c.request("textDocument/completion", map[string]any{"textDocument": map[string]any{"uri": uri}, "position": textDocument(text).Position(at, encUTF16)})
		if m.Error != nil {
			t.Fatalf("completion: %v", m.Error)
		}
		var r struct{ Items []completionItem }
		json.Unmarshal(m.Result, &r)
		return r.Items
	}
	labels := func(items []completionItem) []string {
		var out []string
		for _, it := range items {
			out = append(out, it.Label)
		}
		return out
	}
	has := func(what string, items []completionItem, want ...string) {
		t.Helper()
		ls := labels(items)
		for _, w := range want {
			if !slices.Contains(ls, w) {
				t.Errorf("%s: no %s in %v", what, w, ls)
			}
		}
	}
	// After xs., in the text checked: the methods of List.
	i := strings.Index(text, "OneDvd(xs.") + len("OneDvd(xs.")
	items := complete(text, i)
	has("after xs.", items, "Length", "Append", "Map")
	for _, it := range items {
		if it.Label == "Length" && (it.Kind != kindMethod || !strings.Contains(it.Detail, "Nat")) {
			t.Errorf("item Length: %+v", it)
		}
	}
	// After nat.: the package's exported names.
	i = strings.Index(text, "exact nat.") + len("exact nat.")
	has("after nat.", complete(text, i), "Dvd", "Gcd", "Prime")
	// After nat.O, in the middle of OneDvd: filtered.
	ls := labels(complete(text, i+1))
	if !slices.Contains(ls, "OneDvd") || slices.ContainsFunc(ls, func(l string) bool { return !strings.HasPrefix(l, "O") }) {
		t.Errorf("after nat.O: %v", ls)
	}
	// At the start of a tactic: tactics, hypotheses, and names.
	edited := strings.Replace(text, "\texact nat.OneDvd", "\tom\n\texact nat.OneDvd", 1)
	c.change(uri, 2, edited)
	i = strings.Index(edited, "\tom\n") + 3
	has("at a tactic", complete(edited, i), "omega")
	edited = strings.Replace(text, "\texact nat.OneDvd", "\t\n\texact nat.OneDvd", 1)
	c.change(uri, 3, edited)
	i = strings.Index(edited, "\t\n") + 1
	has("at a tactic", complete(edited, i), "exact", "simp", "xs", "h", "Twice", "nat", "Nat")
	// After a dot typed on a new line, which does not parse: from the
	// text, the hypothesis xs of type List.
	edited = strings.Replace(text, "\texact nat.OneDvd", "\texact xs.\n\texact nat.OneDvd", 1)
	c.change(uri, 4, edited)
	i = strings.Index(edited, "exact xs.") + len("exact xs.")
	has("after a new xs.", complete(edited, i), "Length", "Append")
	edited = strings.Replace(text, "\texact nat.OneDvd", "\texact List.\n\texact nat.OneDvd", 1)
	c.change(uri, 5, edited)
	i = strings.Index(edited, "exact List.") + len("exact List.")
	has("after a new List.", complete(edited, i), "Nil", "Cons")
	c.request("shutdown", nil)
	c.exit()
}

// TestCompletionExercises completes inside a proof of the exercises: the
// hypotheses, and after a dot typed on a hypothesis, the list methods.
func TestCompletionExercises(t *testing.T) {
	path, _ := filepath.Abs("../examples/exercises/lists.gp")
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	text := string(src)
	s := NewServer(strings.NewReader(""), io.Discard, Options{})
	w := makeWorkspace(s)
	if !w.check(path, nil, limit.New(0)) || w.result.pkg == nil {
		t.Fatal("not checked")
	}
	labels := func(items []completionItem) []string {
		var out []string
		for _, it := range items {
			out = append(out, it.Label)
		}
		return out
	}
	// At the start of the tactic after "simp at h".
	i := strings.Index(text, "\texact h.right") + 1
	ls := labels(w.complete(path, text, i, ""))
	for _, want := range []string{"a", "xs", "h", "exact", "simp", "list", "MapLength"} {
		if !slices.Contains(ls, want) {
			t.Errorf("at a tactic: no %s in %v", want, ls)
		}
	}
	// After "xs." typed there, which does not parse.
	edited := text[:i] + "exact xs." + text[i:]
	j := i + len("exact xs.")
	ls = labels(w.complete(path, edited, j, ""))
	for _, want := range []string{"Length", "Reverse", "PermReverse", "LengthFilterLe"} {
		if !slices.Contains(ls, want) {
			t.Errorf("after xs.: no %s in %v", want, ls)
		}
	}
}
