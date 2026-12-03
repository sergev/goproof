package kernel

import "testing"

// preludeInductives returns the inductive types of the test prelude, as
// (level parameters, number of parameters, group) triples.
type indDecl struct {
	lparams []string
	nparams int
	types   []IndType
}

func preludeInductives() []indDecl {
	u := LParam("u")
	return []indDecl{
		{nil, 0, []IndType{{nm("Nat"), typ, []Ctor{
			{nm("Nat", "Zero"), nat},
			{nm("Nat", "Succ"), arrow(nat, nat)},
		}}}},
		{nil, 0, []IndType{{nm("Bool"), typ, []Ctor{
			{nm("Bool", "false"), bool_},
			{nm("Bool", "true"), bool_},
		}}}},
		{nil, 0, []IndType{{nm("True"), prop, []Ctor{
			{nm("True", "Intro"), true_},
		}}}},
		{nil, 0, []IndType{{nm("False"), prop, nil}}},
		// As in Lean, the left side of Eq is a parameter: Refl has no fields.
		{[]string{"u"}, 2, []IndType{{nm("Eq"),
			ipi("A", sortL(u), func(a *Expr) *Expr {
				return pi("x", a, func(*Expr) *Expr { return arrow(a, prop) })
			}),
			[]Ctor{{nm("Eq", "Refl"),
				ipi("A", sortL(u), func(a *Expr) *Expr {
					return ipi("x", a, func(x *Expr) *Expr { return eq(a, x, x, u) })
				})}}}}},
		{nil, 2, []IndType{{nm("And"),
			arrow(prop, arrow(prop, prop)),
			[]Ctor{{nm("And", "Mk"),
				ipi("a", prop, func(a *Expr) *Expr {
					return ipi("b", prop, func(b *Expr) *Expr {
						return pi("left", a, func(*Expr) *Expr {
							return pi("right", b, func(*Expr) *Expr { return and(a, b) })
						})
					})
				})}}}}},
		{nil, 2, []IndType{{nm("Or"),
			arrow(prop, arrow(prop, prop)),
			[]Ctor{
				{nm("Or", "Inl"), ipi("a", prop, func(a *Expr) *Expr {
					return ipi("b", prop, func(b *Expr) *Expr { return arrow(a, or(a, b)) })
				})},
				{nm("Or", "Inr"), ipi("a", prop, func(a *Expr) *Expr {
					return ipi("b", prop, func(b *Expr) *Expr { return arrow(b, or(a, b)) })
				})},
			}}}},
		{[]string{"u"}, 2, []IndType{{nm("Exists"),
			ipi("A", sortL(u), func(a *Expr) *Expr { return arrow(arrow(a, prop), prop) }),
			[]Ctor{{nm("Exists", "Intro"),
				ipi("A", sortL(u), func(a *Expr) *Expr {
					return ipi("p", arrow(a, prop), func(p *Expr) *Expr {
						return pi("w", a, func(w *Expr) *Expr {
							return pi("h", app(p, w), func(*Expr) *Expr {
								return app(cn("Exists", u), a, p)
							})
						})
					})
				})}}}}},
	}
}

func TestBuilderBinders(t *testing.T) {
	// The builder produces the same terms as raw de Bruijn indices.
	got := lam("x", nat, func(x *Expr) *Expr {
		return lam("y", nat, func(y *Expr) *Expr { return app(succ, x) })
	})
	want := Lam("x", BDefault, nat, Lam("y", BDefault, nat, App(succ, BVar(1))))
	if !exprEqual(got, want) {
		t.Errorf("got %s, want %s", got, want)
	}
	if got.hasFVar || got.looseRange != 0 {
		t.Error("builder leaves free or loose variables")
	}
}

func TestPreludePrint(t *testing.T) {
	want := map[string]string{
		"Nat.Succ":     "Nat → Nat",
		"Eq":           "Π{A : Sort(u)}. A → A → Prop",
		"Eq.Refl":      "Π{A : Sort(u)}. Π{x : A}. Eq[u] A x x",
		"And.Mk":       "Π{a : Prop}. Π{b : Prop}. a → b → And a b",
		"Or.Inr":       "Π{a : Prop}. Π{b : Prop}. b → Or a b",
		"Exists.Intro": "Π{A : Sort(u)}. Π{p : A → Prop}. Π(w : A). p w → Exists[u] A p",
		"False":        "Prop",
	}
	seen := 0
	for _, d := range preludeInductives() {
		for _, it := range d.types {
			check := func(n Name, ty *Expr) {
				key := shortName(n)
				if w, ok := want[key]; ok {
					seen++
					if got := ty.String(); got != w {
						t.Errorf("%s : %s, want %s", key, got, w)
					}
				}
				if ty.hasFVar || ty.looseRange != 0 {
					t.Errorf("%s is not closed", key)
				}
			}
			check(it.Name, it.Type)
			for _, c := range it.Ctors {
				check(c.Name, c.Type)
			}
		}
	}
	if seen != len(want) {
		t.Errorf("checked %d of %d declarations", seen, len(want))
	}
}

// TestQualifiedString: names outside the prelude keep their package.
func TestQualifiedString(t *testing.T) {
	e := app(Const(MkName("p", "F"), LZero()), cn("Nat.Zero"))
	if got := e.QualifiedString(); got != `"p".F[0] Nat.Zero` {
		t.Errorf("got %s", got)
	}
	if got := e.String(); got != `F[0] Nat.Zero` {
		t.Errorf("got %s", got)
	}
}
