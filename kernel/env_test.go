package kernel

import (
	"strings"
	"testing"
)

// axiomEnv returns an environment with an axiomatized type of naturals:
// N : Type, z : N, s : N → N, and a proposition P with a proof p.
func axiomEnv(t *testing.T) *Env {
	t.Helper()
	env := NewEnv()
	must(t, env.AddAxiom(nm("N"), nil, typ))
	must(t, env.AddAxiom(nm("z"), nil, cn("N")))
	must(t, env.AddAxiom(nm("s"), nil, arrow(cn("N"), cn("N"))))
	must(t, env.AddAxiom(nm("P"), nil, prop))
	must(t, env.AddAxiom(nm("p"), nil, cn("P")))
	return env
}

func must(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

// mustFail checks that err is a kernel error mentioning want.
func mustFail(t *testing.T, err error, want string) {
	t.Helper()
	if err == nil {
		t.Fatalf("accepted, want error %q", want)
	}
	if _, ok := err.(*Error); !ok {
		t.Fatalf("error %v is not a kernel error", err)
	}
	if !strings.Contains(err.Error(), want) {
		t.Fatalf("error %q does not mention %q", err, want)
	}
}

func TestAddDefinitions(t *testing.T) {
	env := axiomEnv(t)
	N, z, s := cn("N"), cn("z"), cn("s")
	must(t, env.AddDefinition(nm("two"), nil, N, app(s, app(s, z))))
	must(t, env.AddDefinition(nm("twice"), nil, arrow(arrow(N, N), arrow(N, N)),
		lam("f", arrow(N, N), func(f *Expr) *Expr {
			return lam("x", N, func(x *Expr) *Expr { return app(f, app(f, x)) })
		})))
	must(t, env.AddDefinition(nm("four"), nil, N, app(cn("twice"), s, cn("two"))))
	// Universe polymorphism.
	u := LParam("u")
	idTy := ipi("A", sortL(u), func(a *Expr) *Expr { return arrow(a, a) })
	must(t, env.AddDefinition(nm("id"), []string{"u"}, idTy,
		ilam("A", sortL(u), func(a *Expr) *Expr {
			return lam("x", a, func(x *Expr) *Expr { return x })
		})))
	must(t, env.AddDefinition(nm("idN"), nil, arrow(N, N), app(cn("id", LNum(1)), N)))
	must(t, env.AddTheorem(nm("idP"), nil, cn("P"), app(cn("id", LZero()), cn("P"), cn("p"))))
	// A let.
	must(t, env.AddDefinition(nm("three"), nil, N, let("y", N, cn("two"), func(y *Expr) *Expr { return app(s, y) })))

	d, _ := env.Lookup(nm("four"))
	if d.Kind() != DDef || d.height != 2 {
		t.Errorf("four: kind %d, height %d", d.Kind(), d.height)
	}
}

func TestInferSorts(t *testing.T) {
	env := axiomEnv(t)
	N := cn("N")
	u := LParam("u")
	tests := []struct {
		e    *Expr
		want *Expr
	}{
		{N, typ},
		{arrow(N, N), typ},
		{prop, typ},
		// Impredicativity: a function type into Prop is a Prop.
		{pi("x", N, func(*Expr) *Expr { return cn("P") }), prop},
		{pi("Q", prop, func(q *Expr) *Expr { return q }), prop},
		{pi("A", typ, func(a *Expr) *Expr { return a }), Sort(LNum(2))},
		{pi("A", sortL(u), func(a *Expr) *Expr { return a }), Sort(LIMax(LSucc(u), u))},
	}
	for _, tt := range tests {
		c := newChecker(env, Name{}, []string{"u"})
		got := c.infer(tt.e)
		if got.kind != KSort || !levelEquiv(got.level, tt.want.level) {
			t.Errorf("type of %s = %s, want %s", tt.e, got, tt.want)
		}
	}
}

func TestRejectDeclarations(t *testing.T) {
	N, z, s := cn("N"), cn("z"), cn("s")
	tests := []struct {
		name string
		add  func(env *Env) error
		want string
	}{
		{"duplicate", func(env *Env) error { return env.AddAxiom(nm("z"), nil, N) }, "already declared"},
		{"anonymous", func(env *Env) error { return env.AddAxiom(Name{}, nil, N) }, "anonymous"},
		{"duplicate level parameter", func(env *Env) error {
			return env.AddAxiom(nm("x"), []string{"u", "u"}, typ)
		}, "duplicate level parameter u"},
		{"undeclared level parameter", func(env *Env) error {
			return env.AddAxiom(nm("x"), nil, sortL(LParam("u")))
		}, "undeclared level parameter u"},
		{"not a type", func(env *Env) error { return env.AddAxiom(nm("x"), nil, z) }, "not a type"},
		{"loose bound variable", func(env *Env) error { return env.AddAxiom(nm("x"), nil, BVar(0)) }, "loose bound variable"},
		{"free variable", func(env *Env) error { return env.AddAxiom(nm("x"), nil, NewFVar("y", typ)) }, "free variable"},
		{"unknown constant", func(env *Env) error { return env.AddAxiom(nm("x"), nil, cn("Q")) }, "unknown constant"},
		{"level arity", func(env *Env) error { return env.AddAxiom(nm("x"), nil, cn("N", LZero())) }, "level arguments"},
		{"value type", func(env *Env) error { return env.AddDefinition(nm("x"), nil, N, prop) }, "wrong type"},
		{"argument type", func(env *Env) error { return env.AddDefinition(nm("x"), nil, N, app(s, s)) }, "argument has the wrong type"},
		{"not a function", func(env *Env) error { return env.AddDefinition(nm("x"), nil, N, app(z, z)) }, "not a function"},
		{"recursive", func(env *Env) error { return env.AddDefinition(nm("x"), nil, N, app(s, cn("x"))) }, "unknown constant"},
		{"theorem not a Prop", func(env *Env) error { return env.AddTheorem(nm("x"), nil, N, z) }, "not a proposition"},
		{"Type : Type", func(env *Env) error { return env.AddDefinition(nm("x"), nil, typ, typ) }, "wrong type"},
		{"let value", func(env *Env) error {
			return env.AddDefinition(nm("x"), nil, N, let("y", N, prop, func(y *Expr) *Expr { return y }))
		}, "let value"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			env := axiomEnv(t)
			mustFail(t, tt.add(env), tt.want)
			if _, ok := env.Lookup(nm("x")); ok {
				t.Error("rejected declaration was added")
			}
		})
	}
}

func TestErrorMessage(t *testing.T) {
	env := axiomEnv(t)
	err := env.AddDefinition(nm("x"), nil, cn("N"), prop)
	want := `"std/prelude".x: value has the wrong type
  term:     Prop
  expected: N
  actual:   Type`
	if err == nil || err.Error() != want {
		t.Errorf("got %v\nwant %s", err, want)
	}
}
