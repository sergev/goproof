package kernel

import "testing"

// strEnv declares the prelude's strings: Char as a structure around a
// natural number, String as a structure around List[Char].
func strEnv(t *testing.T) *Env {
	t.Helper()
	env := NewEnv()
	must(t, env.InitNat())
	must(t, env.AddInductive([]string{"u"}, 1, []IndType{listType(LParam("u"))}))
	char, str := cn("Char"), cn("String")
	must(t, env.AddInductive(nil, 0, []IndType{{nm("Char"), typ, []Ctor{
		{nm("Char", "Mk"), arrow(nat, char)}}}}))
	must(t, env.AddDefinition(nm("Char", "OfNat"), nil, arrow(nat, char),
		lam("n", nat, func(n *Expr) *Expr { return app(cn("Char.Mk"), n) })))
	charList := app(cn("List", LZero()), char)
	must(t, env.AddInductive(nil, 0, []IndType{{nm("String"), typ, []Ctor{
		{nm("String", "Mk"), arrow(charList, str)}}}}))
	must(t, env.InitString())
	return env
}

func TestStringLiterals(t *testing.T) {
	env := strEnv(t)
	ty, err := env.Infer(StrLit("π!"))
	must(t, err)
	if !exprEqual(ty, cn("String")) {
		t.Errorf("type = %s", ty)
	}
	// The code of the first character, by projections and List.Rec.
	charList := app(cn("List", LZero()), cn("Char"))
	first := lam("s", cn("String"), func(s *Expr) *Expr {
		return app(cn("List.Rec", LNum(1), LZero()), cn("Char"),
			lam("_", charList, func(*Expr) *Expr { return nat }),
			NatLitU(0),
			lam("h", cn("Char"), func(h *Expr) *Expr {
				return lam("t", charList, func(*Expr) *Expr {
					return lam("ih", nat, func(*Expr) *Expr { return Proj(nm("Char"), 0, h) })
				})
			}),
			Proj(nm("String"), 0, s))
	})
	got, err := env.Reduce(app(first, StrLit("π!")))
	must(t, err)
	if !exprEqual(got, NatLitU('π')) {
		t.Errorf("first code = %s", got)
	}
	c := newChecker(env, Name{}, nil)
	if !c.isDefEq(StrLit("a"), strLitToCtor(StrLit("a"))) {
		t.Error("literal ≢ its expansion")
	}
	if c.isDefEq(StrLit("a"), StrLit("b")) {
		t.Error(`"a" ≡ "b"`)
	}
}

func TestInitStringChecks(t *testing.T) {
	env := NewEnv()
	mustFail(t, env.InitString(), "Nat must be initialized")
	must(t, env.InitNat())
	mustFail(t, env.InitString(), "must be declared")
	env = strEnv(t)
	mustFail(t, env.InitString(), "already initialized")
}
