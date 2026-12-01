package kernel

import (
	"sync"
	"testing"
)

var fuzzEnvOnce = sync.OnceValue(func() *Env {
	env := NewEnv()
	if err := env.InitNat(); err != nil {
		panic(err)
	}
	for _, d := range preludeInductives() {
		if n := d.types[0].Name; n == natName || n == boolName {
			continue
		}
		if err := env.AddInductive(d.lparams, d.nparams, d.types); err != nil {
			panic(err)
		}
	}
	if err := env.AddInductive([]string{"u"}, 1, []IndType{listType(LParam("u"))}); err != nil {
		panic(err)
	}
	if err := env.AddQuot(); err != nil {
		panic(err)
	}
	return env
})

// termDecoder turns fuzz input into a term.
type termDecoder struct {
	data []byte
	pos  int
}

func (d *termDecoder) next() byte {
	if d.pos >= len(d.data) {
		return 0
	}
	b := d.data[d.pos]
	d.pos++
	return b
}

func (d *termDecoder) level() *Level {
	switch d.next() % 5 {
	case 0:
		return LZero()
	case 1:
		return LNum(1)
	case 2:
		return LParam("u")
	case 3:
		return LSucc(LParam("u"))
	}
	return LMax(LParam("u"), LNum(1))
}

var fuzzConsts = []struct {
	name    string
	nlevels int
}{
	{"Nat", 0}, {"Nat.Zero", 0}, {"Nat.Succ", 0}, {"Nat.Add", 0}, {"Nat.Mul", 0},
	{"Nat.Sub", 0}, {"Nat.Rec", 1}, {"Bool", 0}, {"Bool.true", 0}, {"Bool.Rec", 1},
	{"Eq", 1}, {"Eq.Refl", 1}, {"Eq.Rec", 2}, {"And", 0}, {"And.Mk", 0}, {"Or", 0},
	{"Or.Inl", 0}, {"Or.Rec", 0}, {"True", 0}, {"True.Intro", 0}, {"False", 0},
	{"False.Rec", 1}, {"Exists", 1}, {"Exists.Intro", 1}, {"List", 1}, {"List.Nil", 1},
	{"List.Cons", 1}, {"List.Rec", 2}, {"Quot", 1}, {"Quot.Mk", 1}, {"Quot.Lift", 2},
}

func (d *termDecoder) expr(depth int) *Expr {
	b := d.next()
	if depth > 6 {
		b %= 3
	}
	switch b % 9 {
	case 0:
		return Sort(d.level())
	case 1:
		c := fuzzConsts[int(d.next())%len(fuzzConsts)]
		ls := make([]*Level, c.nlevels)
		for i := range ls {
			ls[i] = d.level()
		}
		return cn(c.name, ls...)
	case 2:
		return BVar(int(d.next() % 3))
	case 3:
		return App(d.expr(depth+1), d.expr(depth+1))
	case 4:
		return Lam("x", BDefault, d.expr(depth+1), d.expr(depth+1))
	case 5:
		return Pi("x", BDefault, d.expr(depth+1), d.expr(depth+1))
	case 6:
		return Let("x", d.expr(depth+1), d.expr(depth+1), d.expr(depth+1))
	case 7:
		return NatLitU(uint64(d.next()))
	}
	return Proj(nm("And"), int(d.next()%3), d.expr(depth+1))
}

// FuzzKernel checks, on random terms, that the kernel never panics, that
// the type of an accepted term is a well-typed type, and that weak head
// reduction preserves types.
func FuzzKernel(f *testing.F) {
	f.Add([]byte{3, 1, 2, 7, 5})                    // Nat.Succ 5
	f.Add([]byte{4, 1, 0, 2, 0})                    // λ(x : Nat). x
	f.Add([]byte{3, 3, 1, 3, 7, 2, 7, 3})           // Nat.Add 2 3
	f.Add([]byte{5, 0, 0, 2, 0})                    // Π(x : Prop). x
	f.Add([]byte{3, 3, 1, 11, 1, 1, 0, 1, 1, 0, 0}) // Eq.Refl applied
	f.Fuzz(func(t *testing.T, data []byte) {
		env := fuzzEnvOnce()
		e := (&termDecoder{data: data}).expr(0)
		ty, err := env.Infer(e)
		if err != nil {
			return
		}
		tt, err := env.Infer(ty)
		if err != nil {
			t.Fatalf("type of %s is %s, which is ill-typed: %v", e, ty, err)
		}
		c := newChecker(env, Name{}, collectLevelParams(e))
		if s := c.whnf(tt); s.kind != KSort {
			t.Fatalf("type of %s is %s, which is not a type", e, ty)
		}
		// Weak head reduction only: a full normal form can be legitimately
		// huge, as for Nat.Mul 361152 under its binder.
		r := c.whnf(e)
		rt, err := env.Infer(r)
		if err != nil {
			t.Fatalf("%s reduces to the ill-typed %s: %v", e, r, err)
		}
		if !c.isDefEq(rt, ty) {
			t.Fatalf("%s : %s reduces to %s : %s", e, ty, r, rt)
		}
	})
}
