package kernel

import "testing"

func quotEnv(t *testing.T) *Env {
	t.Helper()
	env := preludeEnv(t)
	must(t, env.AddQuot())
	return env
}

func TestQuotTypes(t *testing.T) {
	env := quotEnv(t)
	want := map[string]string{
		"Quot":       "Π{A : Sort(u)}. (A → A → Prop) → Sort(u)",
		"Quot.Mk":    "Π{A : Sort(u)}. Π(r : A → A → Prop). A → Quot[u] A r",
		"Quot.Sound": "Π{A : Sort(u)}. Π{r : A → A → Prop}. Π{a : A}. Π{b : A}. r a b → Eq[u] (Quot[u] A r) (Quot.Mk[u] A r a) (Quot.Mk[u] A r b)",
	}
	for name, w := range want {
		d, ok := env.Lookup(nm(splitDots(name)...))
		if !ok {
			t.Fatalf("%s missing", name)
		}
		if got := d.Type().String(); got != w {
			t.Errorf("%s:\n got  %s\n want %s", name, got, w)
		}
	}
	if d, _ := env.Lookup(quotSound); d.Kind() != DAxiom {
		t.Error("Quot.Sound is an axiom")
	}
	mustFail(t, env.AddQuot(), "already declared")
	mustFail(t, NewEnv().AddQuot(), "Eq must be declared")

	// An Eq whose Refl has an extra field is rejected.
	bad := NewEnv()
	must(t, bad.AddInductive(nil, 0, []IndType{{nm("False"), prop, nil}}))
	u := LParam("u")
	must(t, bad.AddInductive([]string{"u"}, 2, []IndType{{nm("Eq"),
		ipi("A", sortL(u), func(a *Expr) *Expr {
			return pi("x", a, func(*Expr) *Expr { return arrow(a, prop) })
		}),
		[]Ctor{{nm("Eq", "Refl"),
			ipi("A", sortL(u), func(a *Expr) *Expr {
				return ipi("x", a, func(x *Expr) *Expr { return arrow(false_, eq(a, x, x, u)) })
			})}}}}))
	mustFail(t, bad.AddQuot(), "Eq must be declared")
}

func TestQuotLift(t *testing.T) {
	env := quotEnv(t)
	r := lam("a", nat, func(*Expr) *Expr { return lam("b", nat, func(*Expr) *Expr { return true_ }) })
	f := lam("n", nat, func(n *Expr) *Expr { return app(succ, n) })
	h := NewFVar("h", pi("a", nat, func(a *Expr) *Expr {
		return pi("b", nat, func(b *Expr) *Expr {
			return arrow(app(r, a, b), eq(nat, app(f, a), app(f, b), LNum(1)))
		})
	}))
	q := app(cn("Quot.Mk", LNum(1)), nat, r, zero)
	e := app(cn("Quot.Lift", LNum(1), LNum(1)), nat, r, nat, f, h, q)
	c := newChecker(env, Name{}, nil)
	c.infer(e)
	if got := c.whnf(e); !exprEqual(got, app(succ, zero)) {
		t.Errorf("Quot.Lift on Quot.Mk = %s", got)
	}
}

// TestFunext proves function extensionality from Quot.Sound, as in Lean:
// f and g are equal because their classes in the quotient by pointwise
// equality are equal.
func TestFunext(t *testing.T) {
	env := quotEnv(t)
	u, v := LParam("u"), LParam("v")
	uv := LIMax(u, v)
	stmt := ipi("A", sortL(u), func(a *Expr) *Expr {
		return ipi("B", sortL(v), func(b *Expr) *Expr {
			ab := arrow(a, b)
			return ipi("f", ab, func(f *Expr) *Expr {
				return ipi("g", ab, func(g *Expr) *Expr {
					pointwise := pi("x", a, func(x *Expr) *Expr { return eq(b, app(f, x), app(g, x), v) })
					return arrow(pointwise, eq(ab, f, g, uv))
				})
			})
		})
	})
	proof := ilam("A", sortL(u), func(a *Expr) *Expr {
		return ilam("B", sortL(v), func(b *Expr) *Expr {
			ab := arrow(a, b)
			eqv := lam("f", ab, func(f *Expr) *Expr {
				return lam("g", ab, func(g *Expr) *Expr {
					return pi("x", a, func(x *Expr) *Expr { return eq(b, app(f, x), app(g, x), v) })
				})
			})
			quot := app(cn("Quot", uv), ab, eqv)
			mk := func(f *Expr) *Expr { return app(cn("Quot.Mk", uv), ab, eqv, f) }
			// extfunApp q x = Quot.Lift (λf. f x) (λf g h. h x) q
			extfunApp := lam("q", quot, func(q *Expr) *Expr {
				return lam("x", a, func(x *Expr) *Expr {
					return app(cn("Quot.Lift", uv, v), ab, eqv, b,
						lam("f", ab, func(f *Expr) *Expr { return app(f, x) }),
						lam("f", ab, func(f *Expr) *Expr {
							return lam("g", ab, func(g *Expr) *Expr {
								return lam("h", app(eqv, f, g), func(h *Expr) *Expr { return app(h, x) })
							})
						}),
						q)
				})
			})
			return ilam("f", ab, func(f *Expr) *Expr {
				return ilam("g", ab, func(g *Expr) *Expr {
					pointwise := pi("x", a, func(x *Expr) *Expr { return eq(b, app(f, x), app(g, x), v) })
					return lam("h", pointwise, func(h *Expr) *Expr {
						sound := app(cn("Quot.Sound", uv), ab, eqv, f, g, h)
						// congrArg extfunApp sound, by Eq.Rec.
						fa := app(extfunApp, mk(f))
						motive := lam("y", quot, func(y *Expr) *Expr {
							return lam("_", eq(quot, mk(f), y, uv), func(*Expr) *Expr {
								return eq(ab, fa, app(extfunApp, y), uv)
							})
						})
						refl := app(cn("Eq.Refl", uv), ab, fa)
						return app(cn("Eq.Rec", LZero(), uv), quot, mk(f), motive, refl, mk(g), sound)
					})
				})
			})
		})
	})
	must(t, env.AddTheorem(nm("Funext"), []string{"u", "v"}, stmt, proof))
}
