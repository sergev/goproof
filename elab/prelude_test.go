package elab

import (
	"testing"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

func TestPrelude(t *testing.T) {
	env := kernel.NewEnv()
	pkg, err := LoadPrelude(syntax.NewFileSet(), env)
	if err != nil {
		t.Fatal(err)
	}
	for _, n := range []string{"True", "False", "Eq", "Not", "And", "Or", "Iff", "Exists", "Nonempty",
		"Decidable", "Bool", "Nat", "and", "or", "not", "List", "Char", "String", "Prod", "Sigma",
		"ULift", "Quot", "SorryAx", "true", "false"} {
		if pkg.Scope[n] == nil {
			t.Errorf("%s is not in the prelude", n)
		}
	}
	p := &Printer{Env: env, Pkg: "p", Explicit: true}
	for name, want := range map[string]string{
		"Eq":           "func[A Sort(u), a A]() A -> Prop",
		"Eq.Refl":      "func[A Sort(u), a A]() a == a",
		"And.Mk":       "func[a, b Prop]() a -> b -> a && b",
		"Exists.Intro": "func[A Sort(u), p A -> Prop](w A) p(w) -> Exists[A, p]",
		"List":         "func[A Type(u)]() Type(u)",
		"Decidable":    "func[p Prop]() Type",
		"Sigma":        "func[A Type(u), B A -> Type(v)]() Type(max(u, v))",
		"ULift":        "func[A Type(u)]() Type(max(u, v))",
		"not":          "Bool -> Bool",
	} {
		d, ok := env.Lookup(pkg.Scope[splitDots(name)[0]].KName.Append(splitDots(name)[1:]...))
		if !ok {
			t.Errorf("%s not declared", name)
			continue
		}
		if got := p.String(d.Type()); got != want {
			t.Errorf("%s: got %s, want %s", name, got, want)
		}
	}
	r, err := env.Reduce(kernel.App(kernel.Const(pn("and")), kernel.Const(pn("Bool", "true")), kernel.Const(pn("Bool", "false"))))
	if err != nil || p.String(r) != "Bool.false" {
		t.Errorf("and(true, false) = %v, %v", r, err)
	}
}

// TestPreludeReplay replays the prelude's records, built-ins included, into
// a new environment, which then serves as the prelude's.
func TestPreludeReplay(t *testing.T) {
	fset := syntax.NewFileSet()
	env := kernel.NewEnv()
	pkg, err := LoadPrelude(fset, env)
	if err != nil {
		t.Fatal(err)
	}
	recs := env.Records()
	count := map[kernel.RecordKind]int{}
	for _, r := range recs {
		count[r.Kind]++
	}
	if recs[0].Kind != kernel.RecInitNat || count[kernel.RecInitNat] != 1 || count[kernel.RecInitString] != 1 || count[kernel.RecQuot] != 1 {
		t.Fatalf("built-in records: first %d, counts %v", recs[0].Kind, count)
	}
	fresh := kernel.NewEnv()
	for _, r := range recs {
		if err := fresh.Replay(r); err != nil {
			t.Fatalf("%s: %v", r.Name, err)
		}
	}
	for _, r := range recs {
		names := []kernel.Name{r.Name}
		for _, it := range r.Types {
			names = append(names, it.Name, it.Name.Append("Rec"))
			for _, c := range it.Ctors {
				names = append(names, c.Name)
			}
		}
		for _, n := range names {
			if n.IsAnon() {
				continue
			}
			a, _ := env.Lookup(n)
			b, ok := fresh.Lookup(n)
			if !ok || a.Kind() != b.Kind() || !kernel.Equal(a.Type(), b.Type()) {
				t.Errorf("%s differs after replay", n)
			}
		}
	}
	// Literals, strings, and quotients work in the new environment.
	src := `package p

theorem Lit() 2 + 3 == 5 { decide }

theorem Str() "ab" == "ab" { rfl }

theorem Ext(f, g Nat -> Nat, h forall(n Nat) f(n) == g(n)) f == g { funext n; exact h(n) }
`
	f, errs := syntax.ParseFile(fset, "p.gp", []byte(src))
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	diags := diag.NewList(fset)
	Check(fset, []*syntax.SourceFile{f}, fresh, &Config{Path: "p", Universe: pkg}, diags)
	for _, d := range diags.Diagnostics() {
		t.Error(d.Msg)
	}
}
