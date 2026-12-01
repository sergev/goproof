package syntax

import (
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// parseExamples parses every file of a directory, and reports errors.
func parseExamples(t *testing.T, dir string) {
	files, err := filepath.Glob(filepath.Join(dir, "*.gp"))
	if err != nil || len(files) == 0 {
		t.Fatalf("no files in %s: %v", dir, err)
	}
	for _, name := range files {
		src, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		fset := NewFileSet()
		_, errs := ParseFile(fset, name, src)
		for _, e := range errs {
			t.Errorf("%s: %s", fset.Position(e.Pos), e.Msg)
		}
	}
}

func TestParseExamples(t *testing.T) {
	parseExamples(t, "../examples")
}

// errorCheck parses a file of examples/errors, and matches its errors and
// warnings against the ERROR and WARNING comments (see its README).
func errorCheck(t *testing.T, name string) {
	t.Helper()
	fset := NewFileSet()
	f, err := ReadFile(fset, name)
	if err != nil {
		t.Fatal(err)
	}
	want := map[int]*regexp.Regexp{}
	marker := regexp.MustCompile(`// (ERROR|WARNING) "(.*)"`)
	for n := 1; n <= f.LineCount(); n++ {
		if m := marker.FindSubmatch(f.Line(n)); m != nil {
			want[n] = regexp.MustCompile(string(m[2]))
		}
	}
	_, errs := parseFile(f)
	got := map[int]string{}
	for _, e := range errs {
		line := fset.Position(e.Pos).Line
		if got[line] != "" {
			t.Errorf("%s:%d: second diagnostic %q", name, line, e.Msg)
		}
		got[line] = e.Msg
	}
	for line, re := range want {
		if !re.MatchString(got[line]) {
			t.Errorf("%s:%d: got %q, want match for %q", name, line, got[line], re)
		}
	}
	for line, msg := range got {
		if want[line] == nil {
			t.Errorf("%s:%d: unexpected %q", name, line, msg)
		}
	}
}

func TestErrorFiles(t *testing.T) {
	for _, name := range []string{"lexical.gp", "syntax.gp"} {
		errorCheck(t, filepath.Join("../examples/errors", name))
	}
}

func parseSrc(t *testing.T, src string) *SourceFile {
	t.Helper()
	fset := NewFileSet()
	f, errs := ParseFile(fset, "x.gp", []byte(src))
	for _, e := range errs {
		t.Errorf("%s: %s", fset.Position(e.Pos), e.Msg)
	}
	return f
}

func TestDecls(t *testing.T) {
	f := parseSrc(t, `// Package p is a test.
package p

import "std/nat"
import (
	n "std/nat"
	. "std/logic"
	_ "std/inst"
)

var [A Type]
var (
	// Doc of xs.
	xs, ys List[A]
	[M Monoid]
)

// Add adds.
@simp
func add(m, n Nat) Nat decreasing n {
	m
}

func (xs List[A]) length() Nat { 0 }

theorem (h a == b) Symm() b == a {
	rfl
}

theorem T(n Nat) P(n) decreasing ({n, n}) proof { omega } {
	sorry
}

axiom Choice[A Sort(u)](h Nonempty(A)) A

type Set[A Type] = func(A) Prop

type Vec[A Type] inductive(n Nat) {
	// The empty vector.
	Nil                      : Vec[A](0)
	Cons(x A, xs Vec[A](n))  : Vec[A](n + 1)
	Mk[k Nat](v Vec[A](k))
}

type Even inductive(n Nat) Prop {
	Zero : Even(0)
}

type Pos struct {
	n Nat
	h n > 0 // a proof field
}

type And[a, b Prop] struct Prop {
	left  a
	right b
}

type Monoid[M Type] interface {
	Semigroup[M]
	one M
	mulOne(a M) mul(a, one) == a
	gen[N Type](x N) M
	f func(A) B
}

@priority(50)
instance ListMonoid[A Type] Monoid[List[A]] {
	Semigroup: s,
	one:       Nil,
}

#check add
#eval add(2, 3)
#print
`)
	if f.Name.Name != "p" || f.Doc == nil || f.Doc.List[0].Text != "// Package p is a test." {
		t.Errorf("package clause: %v %v", f.Name, f.Doc)
	}
	if len(f.Imports) != 2 || !f.Imports[1].Grouped || len(f.Imports[1].Specs) != 3 {
		t.Fatalf("imports: %v", f.Imports)
	}
	if s := f.Imports[1].Specs; s[0].Name.(*NamedImport).Name.Name != "n" || s[0].Path != "std/nat" ||
		s[0].PathText != `"std/nat"` {
		t.Errorf("named import: %+v", s[0])
	}
	if _, ok := f.Imports[1].Specs[1].Name.(*DotImport); !ok {
		t.Errorf("dot import: %+v", f.Imports[1].Specs[1])
	}
	kinds := ""
	for _, d := range f.Decls {
		kinds += fmt.Sprintf("%T ", d)
	}
	want := "*syntax.VarDecl *syntax.VarDecl *syntax.FuncDecl *syntax.FuncDecl *syntax.TheoremDecl " +
		"*syntax.TheoremDecl *syntax.AxiomDecl *syntax.TypeDecl *syntax.TypeDecl *syntax.TypeDecl " +
		"*syntax.TypeDecl *syntax.TypeDecl *syntax.TypeDecl *syntax.InstanceDecl *syntax.Directive " +
		"*syntax.Directive *syntax.Directive "
	if kinds != want {
		t.Fatalf("declarations:\ngot  %s\nwant %s", kinds, want)
	}
	d := f.Decls
	vars := d[1].(*VarDecl)
	if !vars.Grouped || len(vars.Specs) != 2 || vars.Specs[0].(*ExplicitVar).Doc == nil {
		t.Errorf("var group: %+v", vars)
	}
	add := d[2].(*FuncDecl)
	if add.Doc == nil || add.Doc.List[0].Text != "// Add adds." || len(add.Attrs) != 1 ||
		add.Attrs[0].Name.Name != "simp" || str(add.Decreasing.Measure) != "n" {
		t.Errorf("add: %+v", add)
	}
	if m := d[3].(*FuncDecl); m.Recv.Name.Name != "xs" || str(m.Recv.Type) != "List[A]" || m.Name.Name != "length" {
		t.Errorf("method: %+v", m)
	}
	if th := d[4].(*TheoremDecl); str(th.Recv.Type) != "(a == b)" || str(th.Statement) != "(b == a)" {
		t.Errorf("theorem with receiver: %+v", th)
	}
	if th := d[5].(*TheoremDecl); str(th.Decreasing.Measure) != "[{n, n}]" || th.Decreasing.Proof == nil {
		t.Errorf("decreasing: %+v", th.Decreasing)
	}
	if ax := d[6].(*AxiomDecl); str(ax.Sig) != "[A:Sort(u)](h:Nonempty(A))" || str(ax.Type) != "A" {
		t.Errorf("axiom: %+v", ax)
	}
	if a := d[7].(*TypeDecl).Spec.(*Alias); str(a.Type) != "(func(A) Prop)" {
		t.Errorf("alias: %+v", a)
	}
	vec := d[8].(*TypeDecl).Spec.(*Inductive)
	if params("(", vec.Indices, ")") != "(n:Nat)" || vec.Universe != nil || len(vec.Ctors) != 3 ||
		vec.Ctors[0].Doc == nil || str(vec.Ctors[0].Result) != "Vec[A](0)" ||
		params("(", vec.Ctors[1].Fields, ")") != "(x:A, xs:Vec[A](n))" ||
		params("[", vec.Ctors[2].Implicit, "]") != "[k:Nat]" {
		t.Errorf("inductive: %+v", vec)
	}
	if even := d[9].(*TypeDecl).Spec.(*Inductive); str(even.Universe) != "Prop" {
		t.Errorf("inductive in Prop: %+v", even)
	}
	pos := d[10].(*TypeDecl).Spec.(*Struct)
	if len(pos.Fields) != 2 || str(pos.Fields[1].(*NamedField).Type) != "(n > 0)" {
		t.Errorf("struct: %+v", pos)
	}
	if and := d[11].(*TypeDecl); str(and.Spec.(*Struct).Universe) != "Prop" || params("[", and.Params, "]") != "[a b:Prop]" {
		t.Errorf("struct in Prop: %+v", and)
	}
	mon := d[12].(*TypeDecl).Spec.(*Interface).Members
	if len(mon) != 5 {
		t.Fatalf("members: %d", len(mon))
	}
	if e, ok := mon[0].(*FieldMember).Field.(*EmbeddedField); !ok || str(e.Type) != "Semigroup[M]" {
		t.Errorf("embedded member: %+v", mon[0])
	}
	if m := mon[2].(*Method); m.Name.Name != "mulOne" || str(m.Result) != "(mul(a, one) == a)" {
		t.Errorf("method member: %+v", m)
	}
	if m := mon[3].(*Method); str(m.Sig) != "[N:Type](x:N)" {
		t.Errorf("generic method member: %+v", m)
	}
	if f := mon[4].(*FieldMember).Field.(*NamedField); str(f.Type) != "(func(A) B)" {
		t.Errorf("function-typed member: %+v", f)
	}
	inst := d[13].(*InstanceDecl)
	if inst.Attrs[0].Name.Name != "priority" || str(inst.Attrs[0].Args[0]) != "50" ||
		str(inst.Type) != "Monoid[List[A]]" || len(inst.Members) != 2 || inst.Members[1].Key.Name != "one" {
		t.Errorf("instance: %+v", inst)
	}
	if dir := d[15].(*Directive); dir.Name.Name != "eval" || str(dir.Arg) != "add(2, 3)" {
		t.Errorf("directive: %+v", dir)
	}
	if dir := d[16].(*Directive); dir.Arg != nil {
		t.Errorf("directive without argument: %+v", dir)
	}
}

func TestDeclErrors(t *testing.T) {
	tests := []struct{ src, want string }{
		{"func f() Nat { 0 }", "1:1: unexpected func, expected package clause"},
		{"package p\nfunc f() { 0 }", "2:10: missing result type: func declarations need one"},
		{"package p\nfunc f() Nat\n{ 0 }", "2:13: unexpected newline before {: the body must start on the same line"},
		{"package p\nfunc f() Nat { 0 }\nimport \"x\"", "3:1: imports must appear before other declarations"},
		{"package p\ntype T foo", "2:8: unexpected name foo, expected =, inductive, struct, or interface"},
		{"package p\nx", "2:1: unexpected name x, expected declaration"},
		{"package p\ntype S struct { f(x) }", "2:17: embedded field must be a type name"},
		{"package p\nimport \"\"", "2:8: invalid import path: empty"},
	}
	for _, tt := range tests {
		fset := NewFileSet()
		_, errs := ParseFile(fset, "x.gp", []byte(tt.src))
		var got []string
		for _, e := range errs {
			p := fset.Position(e.Pos)
			got = append(got, fmt.Sprintf("%d:%d: %s", p.Line, p.Column, e.Msg))
		}
		if strings.Join(got, "; ") != tt.want {
			t.Errorf("%q:\ngot  %s\nwant %s", tt.src, strings.Join(got, "; "), tt.want)
		}
	}
}

func TestRecovery(t *testing.T) {
	// Each declaration reports at most one error, and parsing resumes at
	// the next declaration.
	src := "package p\nfunc a() Nat { 1 +* 2 }\nfunc b() Nat { 0755 + 1.5 }\nfunc c() Nat { 0 }\n"
	fset := NewFileSet()
	f, errs := ParseFile(fset, "x.gp", []byte(src))
	if len(errs) != 2 || fset.Position(errs[0].Pos).Line != 2 || fset.Position(errs[1].Pos).Line != 3 {
		t.Errorf("errors: %v", errs)
	}
	if len(f.Decls) != 3 {
		t.Fatalf("got %d declarations", len(f.Decls))
	}
	_, bad1 := f.Decls[0].(*BadDecl)
	_, bad2 := f.Decls[1].(*BadDecl)
	c, ok := f.Decls[2].(*FuncDecl)
	if !bad1 || !bad2 || !ok || c.Name.Name != "c" {
		t.Errorf("declarations: %#v", f.Decls)
	}
}

// TestCleanErrorFiles checks that the files of examples/errors whose
// errors belong to later milestones have no syntax errors.
func TestCleanErrorFiles(t *testing.T) {
	files, _ := filepath.Glob("../examples/errors/*.gp")
	for _, name := range files {
		switch filepath.Base(name) {
		case "lexical.gp", "syntax.gp":
			continue
		}
		fset := NewFileSet()
		f, err := ReadFile(fset, name)
		if err != nil {
			t.Fatal(err)
		}
		_, errs := parseFile(f)
		for _, e := range errs {
			if !e.Warning {
				t.Errorf("%s: %s", fset.Position(e.Pos), e.Msg)
			}
		}
	}
}

// TestParserTotal parses mutated examples: the parser must not panic, and
// must terminate.
func TestParserTotal(t *testing.T) {
	files, _ := filepath.Glob("../examples/*.gp")
	errFiles, _ := filepath.Glob("../examples/errors/*.gp")
	files = append(files, errFiles...)
	inserts := []string{"(", ")", "{", "}", "[", "]", ",", ":", ":=", "func", "case", "default",
		"\n", "'", "\"", "`", "/*", "//", "#check", "@simp", "proof", "if", "else", "switch",
		"_", "0x", "->", "<-", "^", "|", "x'", "Type(", "\xff", "\uFEFF", "数"}
	rng := rand.New(rand.NewPCG(1, 2))
	n := 200
	if testing.Short() {
		n = 20
	}
	for _, name := range files {
		src, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		for range n {
			b := []byte(string(src))
			for range 1 + rng.IntN(4) {
				i := rng.IntN(len(b) + 1)
				switch rng.IntN(3) {
				case 0: // delete
					j := min(len(b), i+rng.IntN(20))
					b = append(b[:i:i], b[j:]...)
				case 1: // insert
					ins := inserts[rng.IntN(len(inserts))]
					b = append(b[:i:i], append([]byte(ins), b[i:]...)...)
				case 2: // duplicate
					j := min(len(b), i+rng.IntN(40))
					b = append(b[:j:j], append([]byte(string(b[i:j])), b[j:]...)...)
				}
			}
			func() {
				defer func() {
					if r := recover(); r != nil {
						t.Fatalf("%s: panic %v on input:\n%s", name, r, b)
					}
				}()
				ParseFile(NewFileSet(), name, b)
			}()
		}
	}
}

func TestDeepNesting(t *testing.T) {
	for _, src := range []string{
		"package p\nfunc f() Nat { " + strings.Repeat("(", 100000) + " }",
		"package p\nfunc f() Nat { " + strings.Repeat("!", 100000) + "x }",
		"package p\nfunc f() Type(" + strings.Repeat("(", 100000) + ") { 0 }",
		"package p\ntheorem t() P { " + strings.Repeat("{ ", 100000) + " }",
		"package p\nfunc f() Nat { switch x { case " + strings.Repeat("{", 100000) + " } }",
	} {
		_, errs := ParseFile(NewFileSet(), "x.gp", []byte(src))
		if len(errs) != 1 || errs[0].Msg != "nesting too deep" {
			t.Errorf("%.40q: got %v", src, errs)
		}
	}
}
