package kernel

import "testing"

func reduceEnv(t *testing.T) *Env {
	t.Helper()
	env := axiomEnv(t)
	N, s := cn("N"), cn("s")
	must(t, env.AddDefinition(nm("twice"), nil, arrow(arrow(N, N), arrow(N, N)),
		lam("f", arrow(N, N), func(f *Expr) *Expr {
			return lam("x", N, func(x *Expr) *Expr { return app(f, app(f, x)) })
		})))
	must(t, env.AddDefinition(nm("two"), nil, N, app(cn("twice"), s, cn("z"))))
	// A type defined as a function type: using a value of type F as a
	// function requires unfolding F.
	must(t, env.AddDefinition(nm("F"), nil, typ, arrow(N, N)))
	must(t, env.AddAxiom(nm("f"), nil, cn("F")))
	must(t, env.AddDefinition(nm("fz"), nil, N, app(cn("f"), cn("z"))))
	must(t, env.AddTheorem(nm("thm"), nil, cn("P"), cn("p")))
	return env
}

func TestWhnf(t *testing.T) {
	env := reduceEnv(t)
	N, z, s := cn("N"), cn("z"), cn("s")
	c := newChecker(env, Name{}, nil)
	tests := []struct {
		name    string
		e, want *Expr
	}{
		{"β", app(lam("x", N, func(x *Expr) *Expr { return app(s, x) }), z), app(s, z)},
		{"β, several arguments", app(cn("twice"), s, z), app(s, app(s, z))},
		{"ζ", let("y", N, z, func(y *Expr) *Expr { return app(s, y) }), app(s, z)},
		{"let-bound variable", NewLetFVar("y", N, app(s, z)), app(s, z)},
		{"δ", cn("F"), arrow(N, N)},
		{"no δ on theorems", cn("thm"), cn("thm")},
		{"no δ on axioms", z, z},
		{"weak head only", app(s, app(cn("twice"), s, z)), app(s, app(cn("twice"), s, z))},
	}
	for _, tt := range tests {
		if got := c.whnf(tt.e); !exprEqual(got, tt.want) {
			t.Errorf("%s: whnf(%s) = %s, want %s", tt.name, tt.e, got, tt.want)
		}
	}
	// whnfCore does not unfold definitions.
	if got := c.whnfCore(cn("F")); !exprEqual(got, cn("F")) {
		t.Errorf("whnfCore unfolded a definition: %s", got)
	}
}

func TestReduce(t *testing.T) {
	env := reduceEnv(t)
	N, z, s := cn("N"), cn("z"), cn("s")
	got, err := env.Reduce(app(cn("twice"), cn("twice"), s, z))
	if err == nil {
		t.Fatalf("ill-typed term reduced to %s", got)
	}
	got, err = env.Reduce(app(cn("twice"), s, cn("two")))
	must(t, err)
	if want := app(s, app(s, app(s, app(s, z)))); !exprEqual(got, want) {
		t.Errorf("got %s, want %s", got, want)
	}
	// Under binders.
	got, err = env.Reduce(lam("x", N, func(x *Expr) *Expr { return app(cn("twice"), s, x) }))
	must(t, err)
	if want := lam("x", N, func(x *Expr) *Expr { return app(s, app(s, x)) }); !exprEqual(got, want) {
		t.Errorf("got %s, want %s", got, want)
	}
}

func TestInfer(t *testing.T) {
	env := reduceEnv(t)
	got, err := env.Infer(cn("twice"))
	must(t, err)
	if got.String() != "(N → N) → N → N" {
		t.Errorf("got %s", got)
	}
	if _, err := env.Infer(app(cn("z"), cn("z"))); err == nil {
		t.Error("ill-typed term accepted")
	}
}
