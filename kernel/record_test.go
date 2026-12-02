package kernel

import "testing"

// TestReplay replays the records of an environment into another, which
// checks them again.
func TestReplay(t *testing.T) {
	env := preludeEnv(t)
	n := len(env.Records())
	must(t, env.AddInductive([]string{"u"}, 1, []IndType{listType(LParam("u"))}))
	must(t, env.AddAxiom(nm("Ax"), nil, prop))
	idNat := lam("n", nat, func(x *Expr) *Expr { return x })
	must(t, env.AddDefinition(nm("Id"), nil, arrow(nat, nat), idNat))
	refl := app(cn("Eq.Refl", LNum(1)), nat, cn("Nat.Zero"))
	must(t, env.AddTheorem(nm("ZeroEq"), nil, eq(nat, cn("Nat.Zero"), cn("Nat.Zero"), LNum(1)), refl))
	recs := env.Records()[n:]
	if len(recs) != 4 {
		t.Fatalf("%d records", len(recs))
	}
	fresh := preludeEnv(t)
	for _, r := range recs {
		must(t, fresh.Replay(r))
	}
	for _, name := range []Name{nm("List"), nm("List", "Cons"), nm("List", "Rec"), nm("Ax"), nm("Id"), nm("ZeroEq")} {
		a, ok1 := env.Lookup(name)
		b, ok2 := fresh.Lookup(name)
		if !ok1 || !ok2 || !Equal(a.Type(), b.Type()) {
			t.Errorf("%s differs after replay", name)
		}
	}
	// A record changed to an ill-typed one is rejected.
	bad := recs[3]
	bad.Value = app(cn("Eq.Refl", LNum(1)), nat, app(cn("Nat.Succ"), cn("Nat.Zero")))
	other := preludeEnv(t)
	mustFail(t, other.Replay(bad), "")
	// And so is one added twice.
	mustFail(t, fresh.Replay(recs[1]), "already declared")
	// Truncating removes them, and they can be added again.
	fresh.Truncate(n)
	if _, ok := fresh.Lookup(nm("List", "Cons")); ok {
		t.Error("List.Cons remains")
	}
	for _, r := range recs {
		must(t, fresh.Replay(r))
	}
}
