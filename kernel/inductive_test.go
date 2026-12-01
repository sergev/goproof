package kernel

import "testing"

// preludeEnv returns an environment with the test prelude's inductive types.
func preludeEnv(t *testing.T) *Env {
	t.Helper()
	env := NewEnv()
	for _, d := range preludeInductives() {
		must(t, env.AddInductive(d.lparams, d.nparams, d.types))
	}
	return env
}

func listType(u *Level) IndType {
	list := func(a *Expr) *Expr { return app(cn("List", u), a) }
	return IndType{nm("List"),
		arrow(sortL(LSucc(u)), sortL(LSucc(u))),
		[]Ctor{
			{nm("List", "Nil"), ipi("A", sortL(LSucc(u)), func(a *Expr) *Expr { return list(a) })},
			{nm("List", "Cons"), ipi("A", sortL(LSucc(u)), func(a *Expr) *Expr {
				return pi("head", a, func(*Expr) *Expr { return arrow(list(a), list(a)) })
			})},
		}}
}

func vecType() IndType {
	vec := func(a, n *Expr) *Expr { return app(cn("Vec"), a, n) }
	return IndType{nm("Vec"),
		arrow(typ, arrow(nat, typ)),
		[]Ctor{
			{nm("Vec", "Nil"), ipi("A", typ, func(a *Expr) *Expr { return vec(a, zero) })},
			{nm("Vec", "Cons"), ipi("A", typ, func(a *Expr) *Expr {
				return ipi("n", nat, func(n *Expr) *Expr {
					return pi("x", a, func(*Expr) *Expr {
						return arrow(vec(a, n), vec(a, app(succ, n)))
					})
				})
			})},
		}}
}

func evenOdd() []IndType {
	even := func(n *Expr) *Expr { return app(cn("Even"), n) }
	odd := func(n *Expr) *Expr { return app(cn("Odd"), n) }
	return []IndType{
		{nm("Even"), arrow(nat, prop), []Ctor{
			{nm("Even", "Zero"), even(zero)},
			{nm("Even", "Succ"), ipi("n", nat, func(n *Expr) *Expr { return arrow(odd(n), even(app(succ, n))) })},
		}},
		{nm("Odd"), arrow(nat, prop), []Ctor{
			{nm("Odd", "Succ"), ipi("n", nat, func(n *Expr) *Expr { return arrow(even(n), odd(app(succ, n))) })},
		}},
	}
}

func TestAddInductive(t *testing.T) {
	env := preludeEnv(t)
	must(t, env.AddInductive([]string{"u"}, 1, []IndType{listType(LParam("u"))}))
	must(t, env.AddInductive(nil, 1, []IndType{vecType()}))
	must(t, env.AddInductive(nil, 0, evenOdd()))

	d, _ := env.Lookup(nm("Vec"))
	if d.Kind() != DInduct || d.ind.nparams != 1 || d.ind.nindices != 1 || !d.ind.isRec || len(d.ind.ctors) != 2 {
		t.Errorf("Vec info = %+v", d.ind)
	}
	c, _ := env.Lookup(nm("Vec", "Cons"))
	if c.Kind() != DCtor || c.ctor.idx != 1 || c.ctor.nfields != 3 {
		t.Errorf("Vec.Cons info = %+v", c.ctor)
	}
	e, _ := env.Lookup(nm("Odd"))
	if !e.ind.isRec || len(e.ind.all) != 2 {
		t.Errorf("Odd info = %+v", e.ind)
	}
	if b, _ := env.Lookup(nm("Bool")); b.ind.isRec {
		t.Error("Bool is not recursive")
	}
	// Constructors can be used.
	_, err := env.Infer(app(cn("List.Cons", LZero()), nat, zero, app(cn("List.Nil", LZero()), nat)))
	must(t, err)
}

func TestRejectInductive(t *testing.T) {
	bad := cn("Bad")
	tests := []struct {
		name    string
		lparams []string
		nparams int
		types   []IndType
		want    string
	}{
		{"non-positive", nil, 0, []IndType{{nm("Bad"), typ, []Ctor{
			{nm("Bad", "Mk"), arrow(arrow(bad, nat), bad)}}}},
			"non-positive"},
		{"nested", nil, 0, []IndType{{nm("Bad"), typ, []Ctor{
			{nm("Bad", "Node"), arrow(app(cn("List", LZero()), bad), bad)}}}},
			"nested"},
		{"field universe", nil, 0, []IndType{{nm("Bad"), typ, []Ctor{
			{nm("Bad", "Mk"), arrow(typ, bad)}}}},
			"larger universe"},
		{"wrong result", nil, 0, []IndType{{nm("Bad"), typ, []Ctor{
			{nm("Bad", "Mk"), nat}}}},
			"must end in its type"},
		{"changed parameter", nil, 1, []IndType{{nm("Bad"), arrow(typ, typ), []Ctor{
			{nm("Bad", "Mk"), pi("A", typ, func(*Expr) *Expr { return app(bad, nat) })}}}},
			"must end in its type"},
		{"index mentions the type", nil, 0, []IndType{{nm("Bad"), arrow(typ, typ), []Ctor{
			{nm("Bad", "Mk"), app(bad, app(bad, nat))}}}},
			"must end in its type"},
		{"not a sort", nil, 0, []IndType{{nm("Bad"), arrow(nat, nat), nil}}, "does not end in a sort"},
		{"mutual parameters", nil, 1, []IndType{
			{nm("Bad"), arrow(typ, typ), nil},
			{nm("Bad2"), arrow(prop, typ), nil}},
			"parameters differ"},
		{"mutual universes", nil, 0, []IndType{
			{nm("Bad"), typ, nil},
			{nm("Bad2"), prop, nil}},
			"same universe"},
		{"duplicate constructor", nil, 0, []IndType{{nm("Bad"), typ, []Ctor{
			{nm("Bad", "Mk"), bad}, {nm("Bad", "Mk"), bad}}}},
			"already declared"},
		{"existing name", nil, 0, []IndType{{nm("Nat"), typ, nil}}, "already declared"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			env := preludeEnv(t)
			must(t, env.AddInductive([]string{"u"}, 1, []IndType{listType(LParam("u"))}))
			n := len(env.decls)
			mustFail(t, env.AddInductive(tt.lparams, tt.nparams, tt.types), tt.want)
			if len(env.decls) != n {
				t.Error("rejected group left declarations behind")
			}
		})
	}
}

func TestPropFieldsMayBeLarge(t *testing.T) {
	// A type in Prop may have fields in any universe, like Exists.
	env := preludeEnv(t)
	must(t, env.AddInductive(nil, 0, []IndType{{nm("Inhabited"), prop, []Ctor{
		{nm("Inhabited", "Mk"), arrow(typ, cn("Inhabited"))}}}}))
}
