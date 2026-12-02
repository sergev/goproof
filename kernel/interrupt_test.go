package kernel

import (
	"errors"
	"testing"
)

var errStop = errors.New("stop")

// stopAfter returns an interrupt that fails at its n-th call, and a
// counter of its calls.
func stopAfter(n int) (func() error, *int) {
	calls := 0
	return func() error {
		calls++
		if calls >= n {
			return errStop
		}
		return nil
	}, &calls
}

// interruptEnv extends reduceEnv with Q : N → Prop.
func interruptEnv(t *testing.T) *Env {
	t.Helper()
	env := reduceEnv(t)
	must(t, env.AddAxiom(nm("Q"), nil, arrow(cn("N"), prop)))
	return env
}

// tower applies twice n times to f: f iterated 2^n times.
func tower(n int, f *Expr) *Expr {
	for range n {
		f = app(cn("twice"), f)
	}
	return f
}

// chain is s applied 2^n times to z, written out.
func chain(n int) *Expr {
	x := cn("z")
	for range 1 << n {
		x = app(cn("s"), x)
	}
	return x
}

// equal is Q(tower) and Q(chain), which are equal only after about
// 6·2^n steps of reduction.
func equal(n int) (*Expr, *Expr) {
	return app(cn("Q"), app(tower(n, cn("s")), cn("z"))), app(cn("Q"), chain(n))
}

func mustInterrupt(t *testing.T, err error) {
	t.Helper()
	if !errors.Is(err, errStop) {
		t.Fatalf("error %v, want an interruption", err)
	}
	if _, ok := err.(*Error); !ok {
		t.Fatalf("error %v is not a kernel error", err)
	}
}

func TestInterruptReduce(t *testing.T) {
	env := interruptEnv(t)
	f, calls := stopAfter(3)
	env.SetInterrupt(f)
	_, err := env.Reduce(app(tower(24, cn("s")), cn("z")))
	mustInterrupt(t, err)
	if *calls != 3 {
		t.Errorf("interrupt called %d times, want 3", *calls)
	}
}

func TestInterruptAdd(t *testing.T) {
	env := interruptEnv(t)
	a, b := equal(16)
	must(t, env.AddAxiom(nm("big"), nil, a))
	f, _ := stopAfter(2)
	env.SetInterrupt(f)
	mustInterrupt(t, env.AddTheorem(nm("t"), nil, b, cn("big")))
	if _, ok := env.Lookup(nm("t")); ok {
		t.Fatal("an interrupted theorem was added")
	}

	// Short enough to finish: accepted under an interrupt that never
	// fails, as without one.
	calls := 0
	never := func() error { calls++; return nil }
	for i, f := range []func() error{nil, never} {
		env := interruptEnv(t)
		env.SetInterrupt(f)
		a, b := equal(10)
		must(t, env.AddAxiom(nm("small"), nil, a))
		if err := env.AddTheorem(nm("t"), nil, b, cn("small")); err != nil {
			t.Fatalf("interrupt %d: %v", i, err)
		}
	}
	if calls == 0 {
		t.Error("the interrupt was never called")
	}
}

func TestInterruptTypeChecker(t *testing.T) {
	env := interruptEnv(t)
	f, _ := stopAfter(1)
	env.SetInterrupt(f)
	tc := env.NewTypeChecker(nil)
	_, err := tc.IsDefEq(equal(16))
	mustInterrupt(t, err)
	// Each query uses the interrupt in effect.
	env.SetInterrupt(nil)
	ok, err := tc.IsDefEq(equal(10))
	if err != nil || !ok {
		t.Fatalf("IsDefEq = %v, %v; want true", ok, err)
	}
}

func TestInterruptReplay(t *testing.T) {
	env := interruptEnv(t)
	a, b := equal(14)
	must(t, env.AddAxiom(nm("big"), nil, a))
	must(t, env.AddTheorem(nm("t"), nil, b, cn("big")))
	recs := env.Records()

	env2 := interruptEnv(t)
	f, _ := stopAfter(1)
	env2.SetInterrupt(f)
	n := len(env2.Records())
	must(t, env2.Replay(recs[n])) // the axiom: too short to be interrupted
	mustInterrupt(t, env2.Replay(recs[n+1]))
}

// ReduceBounded stops a long reduction, finishes a short one, and leaves
// the type checker usable.
func TestReduceBounded(t *testing.T) {
	env := interruptEnv(t)
	tc := env.NewTypeChecker(nil)
	long := app(tower(24, cn("s")), cn("z"))
	if r, ok, err := tc.ReduceBounded(long, 1000); ok || err != nil || r != nil {
		t.Fatalf("ReduceBounded = %v, %v, %v; want stopped", r, ok, err)
	}
	short := app(tower(2, cn("s")), cn("z"))
	r, ok, err := tc.ReduceBounded(short, 100000)
	if !ok || err != nil {
		t.Fatalf("ReduceBounded = %v, %v; want done", ok, err)
	}
	want, err := tc.Reduce(short)
	if err != nil || !Equal(r, want) {
		t.Fatalf("ReduceBounded = %v, want %v (%v)", r, want, err)
	}
	if ok, err := tc.IsDefEq(equal(10)); err != nil || !ok {
		t.Fatalf("after: IsDefEq = %v, %v", ok, err)
	}
}
