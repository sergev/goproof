package kernel

import (
	"slices"
	"testing"
)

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

// FuzzReadd runs sequences of Add, Truncate, and Readd, with records seen
// before or changed: whatever the sequence, the records of the environment
// must replay, checked, into a fresh one, since Readd may only put back
// what was checked in the same place.
func FuzzReadd(f *testing.F) {
	f.Add([]byte{0, 0, 0, 1, 1, 0, 2, 0, 2, 1})
	f.Add([]byte{0, 0, 0, 1, 0, 2, 1, 0, 2, 2, 2, 0})
	f.Add([]byte{0, 1, 3, 0, 1, 0, 2, 3, 1, 1, 2, 4})
	f.Add([]byte{0, 0, 3, 4, 2, 7, 3, 9, 1, 0, 2, 15})
	f.Fuzz(func(t *testing.T, data []byte) {
		env := preludeEnv(t)
		base := len(env.Records())
		idNat := lam("n", nat, func(x *Expr) *Expr { return x })
		zero := lam("n", nat, func(*Expr) *Expr { return cn("Nat.Zero") })
		vals := []*Expr{idNat, zero, nat} // nat is ill-typed as a value
		names := []Name{nm("A"), nm("B"), nm("C")}
		var seen []Record
		for i := 0; i+1 < len(data) && i < 64; i += 2 {
			op, arg := data[i]%4, int(data[i+1])
			switch op {
			case 0:
				env.AddDefinition(names[arg%3], nil, arrow(nat, nat), vals[arg/3%3])
			case 1:
				env.Truncate(base + arg%(len(env.Records())-base+1))
			case 2:
				var r Record
				switch {
				case arg%8 == 7:
					r = Record{Kind: RecInitNat + RecordKind(arg/8%3)} // never kept
				case len(seen) > 0 && arg%4 != 3:
					r = seen[arg%len(seen)]
				default:
					r = Record{Kind: RecDefinition, Name: names[arg%3], Type: arrow(nat, nat), Value: vals[arg/3%3]}
				}
				env.Readd(r)
			case 3:
				if arg%5 == 4 {
					// Out of place here: they fail, and change nothing.
					n := len(env.Records())
					if env.Replay(Record{Kind: RecInitNat + RecordKind(arg/5%2)}) == nil || len(env.Records()) != n {
						t.Fatal("a built-in replayed out of place")
					}
					break
				}
				env.AddAxiom(names[arg%3], nil, prop)
			}
			seen = append(seen, env.Records()[base:]...)
			if len(seen) > 32 {
				seen = seen[len(seen)-32:]
			}
		}
		fresh := preludeEnv(t)
		for _, r := range env.Records()[base:] {
			if err := fresh.Replay(r); err != nil {
				t.Fatalf("record %s does not replay: %v", r.Name, err)
			}
		}
		for _, r := range env.Records()[base:] {
			a, _ := env.Lookup(r.Name)
			b, _ := fresh.Lookup(r.Name)
			if a == nil || b == nil || !Equal(a.Type(), b.Type()) {
				t.Fatalf("%s differs after replay", r.Name)
			}
		}
	})
}

// TestBuiltinRecords replays the records of the built-ins, which check
// what their methods check, and only where those succeed.
func TestBuiltinRecords(t *testing.T) {
	env := strEnv(t)
	for _, d := range preludeInductives() {
		if d.types[0].Name == nm("Eq") {
			must(t, env.AddInductive(d.lparams, d.nparams, d.types))
		}
	}
	must(t, env.AddQuot())
	recs := env.Records()
	var kinds []RecordKind
	for _, r := range recs {
		kinds = append(kinds, r.Kind)
	}
	want := []RecordKind{RecInitNat, RecInductive, RecInductive, RecDefinition, RecInductive, RecInitString, RecInductive, RecQuot}
	if !slices.Equal(kinds, want) {
		t.Fatalf("kinds %v, want %v", kinds, want)
	}
	fresh := NewEnv()
	for _, r := range recs {
		must(t, fresh.Replay(r))
	}
	// Literals, strings, and quotients work after the replay.
	r, err := fresh.Reduce(app(cn("Nat.Add"), NatLitU(2), NatLitU(3)))
	must(t, err)
	if !exprEqual(r, NatLitU(5)) {
		t.Errorf("2 + 3 = %s", r)
	}
	_, err = fresh.Infer(StrLit("a"))
	must(t, err)
	if d, ok := fresh.Lookup(quotSound); !ok || d.Kind() != DAxiom {
		t.Error("no Quot.Sound")
	}

	// Each at most once.
	mustFail(t, fresh.Replay(Record{Kind: RecInitNat}), "already initialized")
	mustFail(t, fresh.Replay(Record{Kind: RecInitString}), "already initialized")
	mustFail(t, fresh.Replay(Record{Kind: RecQuot}), "already declared")
	// What InitNat declared cannot be declared again.
	add := lam("m", nat, func(m *Expr) *Expr { return lam("n", nat, func(*Expr) *Expr { return m }) })
	mustFail(t, fresh.Replay(Record{Kind: RecDefinition, Name: nm("Nat", "Add"), Type: arrow(nat, arrow(nat, nat)), Value: add}), "already declared")

	// Out of place: InitNat after another record, strings and quotients
	// before what they check.
	other := NewEnv()
	must(t, other.AddAxiom(nm("A"), nil, prop))
	mustFail(t, other.Replay(Record{Kind: RecInitNat}), "initialized first")
	mustFail(t, NewEnv().Replay(Record{Kind: RecInitString}), "Nat must be initialized")
	early := NewEnv()
	must(t, early.Replay(Record{Kind: RecInitNat}))
	mustFail(t, early.Replay(Record{Kind: RecInitString}), "must be declared")
	mustFail(t, early.Replay(Record{Kind: RecQuot}), "Eq must be declared")
	// A List of the wrong type.
	list := func(a *Expr) *Expr { return app(cn("List"), a) }
	must(t, early.AddInductive(nil, 1, []IndType{{nm("List"), arrow(typ, typ), []Ctor{
		{nm("List", "Nil"), ipi("A", typ, func(a *Expr) *Expr { return list(a) })},
	}}}))
	mustFail(t, early.Replay(Record{Kind: RecInitString}), "level parameter")

	// Truncate cannot undo a built-in.
	defer func() {
		if recover() == nil {
			t.Error("Truncate below InitNat did not panic")
		}
	}()
	fresh.Truncate(0)
}
