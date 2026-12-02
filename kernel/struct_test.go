package kernel

import (
	"strings"
	"testing"
)

// sigmaType is Sigma[A Type, B A → Type] struct { fst A; snd B(fst) }.
func sigmaType() IndType {
	sigma := func(a, b *Expr) *Expr { return app(cn("Sigma"), a, b) }
	return IndType{nm("Sigma"),
		pi("A", typ, func(a *Expr) *Expr { return arrow(arrow(a, typ), typ) }),
		[]Ctor{{nm("Sigma", "Mk"),
			ipi("A", typ, func(a *Expr) *Expr {
				return ipi("B", arrow(a, typ), func(b *Expr) *Expr {
					return pi("fst", a, func(fst *Expr) *Expr {
						return arrow(app(b, fst), sigma(a, b))
					})
				})
			})}}}
}

func structEnv(t *testing.T) *Env {
	t.Helper()
	env := preludeEnv(t)
	must(t, env.AddInductive(nil, 2, []IndType{sigmaType()}))
	return env
}

func TestProjections(t *testing.T) {
	env := structEnv(t)
	vec := lam("n", nat, func(*Expr) *Expr { return nat }) // a constant family
	sig := app(cn("Sigma"), nat, vec)
	x := NewFVar("x", sig)
	c := newChecker(env, Name{}, nil)

	// The type of the second field depends on the first.
	if got := c.infer(Proj(nm("Sigma"), 1, x)); !c.isDefEq(got, app(vec, Proj(nm("Sigma"), 0, x))) {
		t.Errorf("type of x.2 = %s", got)
	}
	// Projections reduce on constructors.
	mk := app(cn("Sigma.Mk"), nat, vec, zero, app(succ, zero))
	if got := c.whnf(Proj(nm("Sigma"), 1, mk)); !exprEqual(got, app(succ, zero)) {
		t.Errorf("Mk(...).2 = %s", got)
	}
	// Structure η: x ≡ Mk(x.1, x.2).
	eta := app(cn("Sigma.Mk"), nat, vec, Proj(nm("Sigma"), 0, x), Proj(nm("Sigma"), 1, x))
	if !c.isDefEq(x, eta) || !c.isDefEq(eta, x) {
		t.Error("structure η")
	}
	// Projections of a proof of And.
	a, b := NewFVar("a", prop), NewFVar("b", prop)
	h := NewFVar("h", and(a, b))
	if got := c.infer(Proj(nm("And"), 0, h)); !exprEqual(got, a) {
		t.Errorf("type of h.1 = %s", got)
	}
}

func TestProjectionErrors(t *testing.T) {
	env := structEnv(t)
	tests := []struct {
		name string
		e    *Expr
		want string
	}{
		{"field index", Proj(nm("And"), 2, NewFVar("h", and(true_, true_))), "no field 3"},
		{"wrong structure", Proj(nm("Sigma"), 0, NewFVar("h", and(true_, true_))), "not of the structure type"},
		{"not a structure", Proj(nm("Nat"), 0, NewFVar("n", nat)), "not a structure"},
		// The kernel case of examples/testdata/errors/elim.gp, through a projection.
		{"data out of a proof", Proj(nm("Exists"), 0, NewFVar("h",
			app(cn("Exists", LNum(1)), nat, lam("n", nat, func(*Expr) *Expr { return true_ })))),
			"data out of a proof"},
	}
	for _, tt := range tests {
		c := newChecker(env, Name{}, nil)
		var err error
		func() {
			defer catch(&err)
			c.infer(tt.e)
		}()
		if err == nil {
			t.Errorf("%s: accepted", tt.name)
		} else if !strings.Contains(err.Error(), tt.want) {
			t.Errorf("%s: error %q does not mention %q", tt.name, err, tt.want)
		}
	}
}

func TestRecOnStructureValue(t *testing.T) {
	// Sigma.Rec reduces on a variable by η-expanding it.
	env := structEnv(t)
	vec := lam("n", nat, func(*Expr) *Expr { return nat })
	sig := app(cn("Sigma"), nat, vec)
	x := NewFVar("x", sig)
	first := app(cn("Sigma.Rec", LNum(1)), nat, vec,
		lam("_", sig, func(*Expr) *Expr { return nat }),
		lam("a", nat, func(a *Expr) *Expr {
			return lam("b", nat, func(*Expr) *Expr { return a })
		}),
		x)
	c := newChecker(env, Name{}, nil)
	if !c.isDefEq(first, Proj(nm("Sigma"), 0, x)) {
		t.Errorf("Sigma.Rec on a variable does not reduce: %s", c.whnf(first))
	}
}
