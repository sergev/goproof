package format

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"goproof/syntax"
)

// dump returns the AST of src without positions, and its comments.
func dump(t *testing.T, name string, src []byte) (string, []string) {
	t.Helper()
	fset := syntax.NewFileSet()
	f, errs := syntax.ParseFile(fset, name, src)
	for _, e := range errs {
		if !e.Warning {
			t.Fatalf("%s: %s\n%s", fset.Position(e.Pos), e.Msg, src)
		}
	}
	var b strings.Builder
	syntax.Dump(&b, nil, f)
	var comments []string
	for _, g := range f.Comments {
		for _, c := range g.List {
			comments = append(comments, c.Text)
		}
	}
	return b.String(), comments
}

// check formats src and verifies that formatting keeps the AST and the
// comments, and is idempotent.
func check(t *testing.T, name string, src []byte) []byte {
	t.Helper()
	out, err := Source(name, src)
	if err != nil {
		t.Fatalf("%s: %v", name, err)
	}
	ast1, c1 := dump(t, name, src)
	ast2, c2 := dump(t, name, out)
	if ast1 != ast2 {
		t.Errorf("%s: formatting changed the AST; output:\n%s", name, out)
	}
	if strings.Join(c1, "\n") != strings.Join(c2, "\n") {
		t.Errorf("%s: formatting changed the comments:\n%q\n%q", name, c1, c2)
	}
	again, err := Source(name, out)
	if err != nil {
		t.Fatalf("%s: reformatting: %v", name, err)
	}
	if !bytes.Equal(out, again) {
		t.Errorf("%s: formatting is not idempotent:\n%s\nthen\n%s", name, out, again)
	}
	return out
}

func sources(t *testing.T) []string {
	files, _ := filepath.Glob("../examples/*.gp")
	errFiles, _ := filepath.Glob("../examples/testdata/errors/*.gp")
	for _, f := range errFiles {
		switch filepath.Base(f) {
		case "lexical.gp", "syntax.gp":
		default:
			files = append(files, f)
		}
	}
	return files
}

func TestExamples(t *testing.T) {
	for _, name := range sources(t) {
		src, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		if out := check(t, name, src); !bytes.Equal(out, src) {
			t.Errorf("%s is not formatted", name)
		}
	}
}

func TestFormat(t *testing.T) {
	tests := []struct{ src, want string }{
		// Indentation with tabs; Unicode spellings become ASCII (§4.6).
		{"package p\nfunc f(x ℕ) Prop {\n    ∀(y ℕ) x ≤ y ∧ ¬(x ≠ y) → x ≥ y ↔ ∃(z ℕ) True\n}\n",
			"package p\nfunc f(x ℕ) Prop {\n\tforall(y ℕ) x <= y && !(x != y) -> x >= y <-> exists(z ℕ) True\n}\n"},
		// Operator spacing by precedence, as gofmt does.
		{"package p\nfunc f() Nat { a+b*c }\nfunc g() Nat { f(a+b, c*d) }\nfunc h() Nat { x ^ 2 + 1 }\nfunc k() Nat { a - -b }\n",
			"package p\nfunc f() Nat { a + b*c }\nfunc g() Nat { f(a+b, c*d) }\nfunc h() Nat { x^2 + 1 }\nfunc k() Nat { a - -b }\n"},
		// Blank lines: runs collapse to one, and none start a block.
		{"package p\n\n\n\nfunc f() Nat {\n\n\tx := 1\n\n\n\tx\n}\n",
			"package p\n\nfunc f() Nat {\n\tx := 1\n\n\tx\n}\n"},
		// Items that share a line stay joined with "; ".
		{"package p\ntheorem T() P {\n\tcases a; all { rfl }\n\tsimp add;   rewrite ih\n}\n",
			"package p\ntheorem T() P {\n\tcases a; all { rfl }\n\tsimp add; rewrite ih\n}\n"},
		// Alignment of fields, cases, keyed elements, and comments.
		{"package p\ntype S struct {\n\tx Nat // a\n\tlonger Nat // b\n}\n",
			"package p\ntype S struct {\n\tx      Nat // a\n\tlonger Nat // b\n}\n"},
		{"package p\nfunc f(n Nat) Nat {\n\tswitch n { // c\n\tcase Zero: 1\n\tcase Succ(k): k\n\t}\n}\n",
			"package p\nfunc f(n Nat) Nat {\n\tswitch n { // c\n\tcase Zero:    1\n\tcase Succ(k): k\n\t}\n}\n"},
		{"package p\ninstance I M[Nat] {\n\ta: 1,\n\tlonger: 2}\n",
			"package p\ninstance I M[Nat] {\n\ta:      1,\n\tlonger: 2,\n}\n"},
		// Multi-line argument lists get trailing commas.
		{"package p\nfunc f() Nat {\n\tg(a,\n\t\tb)\n}\n",
			"package p\nfunc f() Nat {\n\tg(\n\t\ta,\n\t\tb,\n\t)\n}\n"},
		// Attributes on lines of their own; line breaks after operators kept.
		{"package p\n@simp theorem T() a ==\n    b { rfl }\n",
			"package p\n@simp\ntheorem T() a ==\n\tb { rfl }\n"},
		// Literals keep their spelling.
		{"package p\nfunc f() Nat { 0xFF + 1_000 }\n", "package p\nfunc f() Nat { 0xFF + 1_000 }\n"},
	}
	for _, tt := range tests {
		out := check(t, "x.gp", []byte(tt.src))
		if string(out) != tt.want {
			t.Errorf("%q:\ngot\n%s\nwant\n%s", tt.src, out, tt.want)
		}
	}
}

func TestFormatErrors(t *testing.T) {
	if _, err := Source("x.gp", []byte("package p\nfunc f( {")); err == nil {
		t.Error("formatted a file with syntax errors")
	}
}
