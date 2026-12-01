package elab

import (
	"testing"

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
