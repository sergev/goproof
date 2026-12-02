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

// TestReadd puts back truncated records: only in order, only equal ones,
// and only while nothing else has been added.
func TestReadd(t *testing.T) {
	env := preludeEnv(t)
	n := len(env.Records())
	must(t, env.AddInductive([]string{"u"}, 1, []IndType{listType(LParam("u"))}))
	idNat := lam("n", nat, func(x *Expr) *Expr { return x })
	must(t, env.AddDefinition(nm("Id"), nil, arrow(nat, nat), idNat))
	refl := app(cn("Eq.Refl", LNum(1)), nat, cn("Nat.Zero"))
	zeroEq := eq(nat, cn("Nat.Zero"), cn("Nat.Zero"), LNum(1))
	must(t, env.AddTheorem(nm("ZeroEq"), nil, zeroEq, refl))
	recs := env.Records()[n:]

	env.Truncate(n)
	if r, ok := env.Next(); !ok || r.Name != recs[0].Name {
		t.Fatalf("Next after Truncate: %v %v", r.Name, ok)
	}
	// Out of order: refused, and the environment is unchanged.
	if env.Readd(recs[1]) {
		t.Error("Readd of the second record first")
	}
	if _, ok := env.Lookup(nm("Id")); ok {
		t.Error("Id present after a refused Readd")
	}
	// In order: the declarations are back, with their generated ones.
	if !env.Readd(recs[0]) {
		t.Fatal("Readd of the first record")
	}
	for _, name := range []Name{nm("List"), nm("List", "Cons"), nm("List", "Rec")} {
		if _, ok := env.Lookup(name); !ok {
			t.Errorf("%s missing after Readd", name)
		}
	}
	// A record that differs, as a definition with another value: refused.
	other := recs[1]
	other.Value = lam("n", nat, func(*Expr) *Expr { return cn("Nat.Zero") })
	if env.Readd(other) {
		t.Error("Readd of a changed definition")
	}
	if !env.Readd(recs[1]) {
		t.Fatal("Readd of the second record")
	}
	// An Add in between ends it: the rest must be checked again.
	must(t, env.AddAxiom(nm("Ax"), nil, prop))
	if env.Readd(recs[2]) {
		t.Error("Readd after an Add")
	}
	if _, ok := env.Next(); ok {
		t.Error("Next after an Add")
	}
	if _, ok := env.Lookup(nm("ZeroEq")); ok {
		t.Error("ZeroEq present")
	}
	must(t, env.AddTheorem(nm("ZeroEq"), nil, zeroEq, refl))

	// A theorem with another statement, or another kind: refused.
	env.Truncate(n + 2)
	changed := Record{Kind: RecTheorem, Name: nm("Ax"), Type: zeroEq, Value: refl}
	if env.Readd(changed) {
		t.Error("Readd of an axiom as a theorem")
	}
	// A failed Add ends it too.
	mustFail(t, env.AddDefinition(nm("Bad"), nil, nat, prop), "")
	if _, ok := env.Next(); ok {
		t.Error("Next after a failed Add")
	}
	// Replay ends it.
	env.Truncate(n)
	must(t, env.Replay(recs[0]))
	if env.Readd(recs[1]) {
		t.Error("Readd after Replay")
	}
}

// TestTruncateAgain truncates while records are kept: those removed come
// before them, so that Readd puts all back in order.
func TestTruncateAgain(t *testing.T) {
	env := preludeEnv(t)
	n := len(env.Records())
	idNat := lam("n", nat, func(x *Expr) *Expr { return x })
	must(t, env.AddDefinition(nm("A"), nil, arrow(nat, nat), idNat))
	must(t, env.AddDefinition(nm("B"), nil, arrow(nat, nat), idNat))
	must(t, env.AddDefinition(nm("C"), nil, arrow(nat, nat), idNat))
	recs := env.Records()[n:]
	env.Truncate(n)
	if !env.Readd(recs[0]) || !env.Readd(recs[1]) {
		t.Fatal("Readd of A and B")
	}
	// A check canceled after B: all three are kept, in order.
	env.Truncate(n)
	for _, r := range recs {
		if !env.Readd(r) {
			t.Fatalf("Readd of %s after a second Truncate", r.Name)
		}
	}
	// An Add drops what is kept: a later Truncate keeps only what it
	// removes.
	env.Truncate(n + 1)
	must(t, env.AddAxiom(nm("Ax"), nil, prop))
	env.Truncate(n + 1)
	if r, ok := env.Next(); !ok || r.Name != nm("Ax") {
		t.Fatalf("Next: %v", r.Name)
	}
	if env.Readd(recs[1]) {
		t.Error("Readd of B after an Add")
	}
}
