package kernel

import "testing"

func TestDefEq(t *testing.T) {
	env := reduceEnv(t)
	must(t, env.AddAxiom(nm("Q"), nil, prop))
	must(t, env.AddAxiom(nm("q1"), nil, cn("P")))
	must(t, env.AddAxiom(nm("g"), nil, arrow(cn("N"), cn("N"))))
	N, z, s, g := cn("N"), cn("z"), cn("s"), cn("g")
	uu, uv := LParam("u"), LParam("v")
	tests := []struct {
		name string
		a, b *Expr
		eq   bool
	}{
		{"δ, β", cn("two"), app(s, app(s, z)), true},
		{"definitions of different heights", app(cn("twice"), s, cn("two")), app(s, app(s, app(s, app(s, z)))), true},
		{"same head, equal arguments", app(cn("twice"), s, z), app(cn("twice"), s, z), true},
		{"same head, arguments equal after reduction", app(cn("twice"), g, cn("two")), app(cn("twice"), g, app(s, app(s, z))), true},
		{"definition against its body", cn("twice"), lam("f", arrow(N, N), func(f *Expr) *Expr {
			return lam("x", N, func(x *Expr) *Expr { return app(f, app(f, x)) })
		}), true},
		{"η", lam("x", N, func(x *Expr) *Expr { return app(g, x) }), g, true},
		{"η, reversed", g, lam("x", N, func(x *Expr) *Expr { return app(g, x) }), true},
		{"proof irrelevance", cn("p"), cn("q1"), true},
		{"ζ", let("y", N, z, func(y *Expr) *Expr { return app(s, y) }), app(s, z), true},
		{"binder names", pi("a", N, func(*Expr) *Expr { return N }), arrow(N, N), true},
		{"sorts", sortL(LMax(uu, uv)), sortL(LMax(uv, uu)), true},
		{"different axioms", z, app(s, z), false},
		{"different propositions", cn("P"), cn("Q"), false},
		{"different functions", s, g, false},
		{"different sorts", prop, typ, false},
		{"different binders", arrow(N, N), arrow(N, prop), false},
	}
	for _, tt := range tests {
		c := newChecker(env, Name{}, []string{"u", "v"})
		if got := c.isDefEq(tt.a, tt.b); got != tt.eq {
			t.Errorf("%s: isDefEq(%s, %s) = %v", tt.name, tt.a, tt.b, got)
		}
	}
}

func TestDefEqInDeclarations(t *testing.T) {
	env := reduceEnv(t)
	N, z := cn("N"), cn("z")
	// The declared type is a definition that unfolds to the value's type.
	must(t, env.AddDefinition(nm("T"), nil, typ, N))
	must(t, env.AddDefinition(nm("x"), nil, cn("T"), z))
	// A proof whose type matches the statement only up to δ.
	must(t, env.AddDefinition(nm("Pdef"), nil, prop, cn("P")))
	must(t, env.AddTheorem(nm("pd"), nil, cn("Pdef"), cn("p")))
}
