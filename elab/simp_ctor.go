package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// ctorEq rewrites an equation between constructors (§7.8): to False if
// they differ, to the equations of their fields if they are the same. It
// returns the result and a proof of p <-> result, or nil.
func (s *simpRun) ctorEq(p *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	f, eq := kernel.AppArgs(p)
	if !isPrelude(f, "Eq") || len(eq) != 3 || e.isProp(&syntax.Name{}, eq[0]) {
		return nil, nil
	}
	A, a, b := eq[0], eq[1], eq[2]
	ca, cb := e.ctorHead(s.pos, a), e.ctorHead(s.pos, b)
	if ca == nil || cb == nil {
		return nil, nil
	}
	if *ca != *cb {
		h := kernel.NewLocal("h", kernel.BDefault, p)
		nc := e.noConfusionApp(eq, h, preludeConst("False"), kernel.LZero(), s.pos)
		if nc == nil {
			return nil, nil
		}
		return preludeConst("False"), kernel.App(preludeConst("IffFalseIntro"), p, kernel.LamOver([]*kernel.Expr{h}, nc))
	}

	// The same constructor, applied on both sides.
	fa, xs := kernel.AppArgs(a)
	fb, ys := kernel.AppArgs(b)
	if fa.Kind() != kernel.KConst || fb.Kind() != kernel.KConst || fa.ConstName() != *ca || fb.ConstName() != *ca {
		return nil, nil
	}
	d, _ := e.c.env.Lookup(*ca)
	ci, _ := d.Ctor()
	np := ci.NumParams
	if len(xs) != np+ci.NumFields || len(ys) != len(xs) {
		return nil, nil
	}
	// The equations of the fields that are not proofs. A field whose type
	// depends on an earlier field would need HEq: not handled.
	ty := kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), fa.Levels())
	for _, x := range xs[:np] {
		ty = kernel.Instantiate(e.whnf(s.pos, ty).Body(), x)
	}
	var locals, eqs, fieldTys []*kernel.Expr
	var idx []int
	for j := np; j < len(xs); j++ {
		w := e.whnf(s.pos, ty)
		if w.Kind() != kernel.KPi {
			return nil, nil
		}
		fty := w.Type()
		if kernel.Abstract(fty, locals...).HasLooseBVars() {
			return nil, nil
		}
		x := kernel.NewLocal("x", kernel.BDefault, fty)
		locals = append(locals, x)
		ty = kernel.Instantiate(w.Body(), x)
		if e.isProp(&syntax.Name{}, fty) {
			continue
		}
		l := e.sortOfType(s.pos, fty)
		eqs = append(eqs, kernel.App(preludeConst("Eq", l), fty, xs[j], ys[j]))
		fieldTys = append(fieldTys, fty)
		idx = append(idx, j)
	}
	n := len(eqs)
	// conj(k) is eqs[k] && … && eqs[n-1], or True.
	var conj func(k int) *kernel.Expr
	conj = func(k int) *kernel.Expr {
		switch n - k {
		case 0:
			return preludeConst("True")
		case 1:
			return eqs[k]
		}
		return kernel.App(preludeConst("And"), eqs[k], conj(k+1))
	}
	q := conj(0)

	// mp: from a == b by NoConfusion, the fields' equations.
	h := kernel.NewLocal("h", kernel.BDefault, p)
	hs := make([]*kernel.Expr, n)
	for k := range hs {
		hs[k] = kernel.NewLocal("h", kernel.BDefault, eqs[k])
	}
	var pair func(k int) *kernel.Expr
	pair = func(k int) *kernel.Expr {
		switch n - k {
		case 0:
			return preludeConst("True.Intro")
		case 1:
			return hs[k]
		}
		return kernel.App(preludeConst("And.Mk"), eqs[k], conj(k+1), hs[k], pair(k+1))
	}
	nc := e.noConfusionApp(eq, h, q, kernel.LZero(), s.pos)
	if nc == nil {
		return nil, nil
	}
	mp := kernel.LamOver([]*kernel.Expr{h}, kernel.App(nc, kernel.LamOver(hs, pair(0))))

	// mpr: from the equations, rewrite each field of a to that of b.
	c := kernel.NewLocal("c", kernel.BDefault, q)
	and := kernel.MkName(preludePath, "And")
	lr := e.sortOfType(s.pos, A)
	cur := slices.Clone(xs)
	prev, rest := a, c
	var proof *kernel.Expr
	for k, j := range idx {
		hk := rest
		if k < n-1 {
			hk, rest = kernel.Proj(and, 0, rest), kernel.Proj(and, 1, rest)
		}
		next, step := s.congrArg(fa, cur, j, ys[j], hk, fieldTys[k], A, lr)
		proof = eqTrans(A, lr, a, prev, next, proof, step)
		prev = next
	}
	if proof == nil {
		// Proofs differ at most: a and b are equal by proof irrelevance.
		proof = kernel.App(preludeConst("Eq.Refl", lr), A, a)
	}
	mpr := kernel.LamOver([]*kernel.Expr{c}, proof)
	return q, kernel.App(preludeConst("Iff.Mk"), p, q, mp, mpr)
}
