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
	// The equations of the fields that are not proofs. A field that is not
	// a proof, with a type that depends on an earlier field, would need
	// HEq: not handled. Proofs may depend on earlier fields.
	ty := kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), fa.Levels())
	for _, x := range xs[:np] {
		ty = kernel.Instantiate(e.whnf(s.pos, ty).Body(), x)
	}
	var locals, eqs, fieldTys []*kernel.Expr
	var idx []int
	var fs ctorFields
	for j := np; j < len(xs); j++ {
		w := e.whnf(s.pos, ty)
		if w.Kind() != kernel.KPi {
			return nil, nil
		}
		fty := w.Type()
		proof := e.isProp(&syntax.Name{}, fty)
		if !proof && kernel.Abstract(fty, locals...).HasLooseBVars() {
			return nil, nil
		}
		x := kernel.NewLocal("x", kernel.BDefault, fty)
		locals = append(locals, x)
		fs.types = append(fs.types, fty)
		fs.proof = append(fs.proof, proof)
		ty = kernel.Instantiate(w.Body(), x)
		if proof {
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
		fs.np, fs.locals = np, locals
		var next, step *kernel.Expr
		if fs.dependents(j) {
			next, step = s.recArg(fa, cur, j, ys[j], hk, fieldTys[k], A, lr, &fs)
		} else {
			next, step = s.congrArg(fa, cur, j, ys[j], hk, fieldTys[k], A, lr)
		}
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

// ctorFields are the fields of a constructor: their types, over locals
// for the fields, and which are proofs. The first np arguments are
// parameters.
type ctorFields struct {
	np     int
	locals []*kernel.Expr
	types  []*kernel.Expr
	proof  []bool
}

// dependents reports whether a proof after argument j has a type that
// depends on it.
func (fs *ctorFields) dependents(j int) bool {
	x := fs.locals[j-fs.np]
	for i := j - fs.np + 1; i < len(fs.types); i++ {
		if fs.proof[i] && kernel.Abstract(fs.types[i], x).HasLooseBVars() {
			return true
		}
	}
	return false
}

// recArg rewrites argument j of f(cur…), of type aty, to b by h, as
// congrArg does, where proofs after it depend on it: they are cast along
// the equation, and the step is an Eq.Rec. It updates cur.
func (s *simpRun) recArg(f *kernel.Expr, cur []*kernel.Expr, j int, b, h, aty, resTy *kernel.Expr, lr *kernel.Level, fs *ctorFields) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	a := cur[j]
	la := e.sortOfType(s.pos, aty)
	eqTo := func(z *kernel.Expr) *kernel.Expr { return kernel.App(preludeConst("Eq", la), aty, a, z) }
	z := kernel.NewLocal("z", kernel.BDefault, aty)
	ez := kernel.NewLocal("e", kernel.BDefault, eqTo(z))
	ctx := slices.Clone(cur)
	ctx[j] = z
	x := fs.locals[j-fs.np]
	for k := j + 1; k < len(cur); k++ {
		i := k - fs.np
		if !fs.proof[i] || !kernel.Abstract(fs.types[i], x).HasLooseBVars() {
			continue
		}
		// cur[k] : T(…, a, …) becomes Eq.Rec(cur[k], ez) : T(…, z, …).
		w := kernel.NewLocal("w", kernel.BDefault, aty)
		ew := kernel.NewLocal("e", kernel.BDefault, eqTo(w))
		vals := slices.Clone(cur[fs.np:k])
		vals[j-fs.np] = w
		T := kernel.Instantiate(kernel.Abstract(fs.types[i], fs.locals[:i]...), vals...)
		motive := kernel.LamOver([]*kernel.Expr{w, ew}, T)
		ctx[k] = kernel.App(preludeConst("Eq.Rec", kernel.LZero(), la), aty, a, motive, cur[k], z, ez)
	}
	from := kernel.App(f, cur...)
	motive := kernel.LamOver([]*kernel.Expr{z, ez}, kernel.App(preludeConst("Eq", lr), resTy, from, kernel.App(f, ctx...)))
	refl := kernel.App(preludeConst("Eq.Refl", lr), resTy, from)
	step := kernel.App(preludeConst("Eq.Rec", kernel.LZero(), la), aty, a, motive, refl, b, h)
	for k := range ctx {
		ctx[k] = kernel.Instantiate(kernel.Abstract(ctx[k], z, ez), b, h)
	}
	copy(cur, ctx)
	return kernel.App(f, cur...), step
}
