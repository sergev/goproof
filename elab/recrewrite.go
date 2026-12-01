package elab

import (
	"fmt"
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// rewriter replaces the recursive calls in the body of a recursive
// function, for structural and well-founded recursion. Both give the body
// locals that track what recursion may use: Belows, or the induction
// hypothesis of WellFounded.Fix. Their types mention the parameters, so
// each T.CasesOn on a local that they mention generalizes them, as a
// switch generalizes the locals that depend on its scrutinee: each case
// then sees them at its constructor.
type rewriter struct {
	c    *checker
	e    *elab
	call func(rw *rewriter, o recOcc, args []*kernel.Expr, sc rscope) *kernel.Expr
}

// rscope is what the rewriter knows at a subterm.
type rscope struct {
	tracked []*kernel.Expr // the tracking locals
	cur     []*kernel.Expr // the values of the parameters, refined by cases
	ctx     []*kernel.Expr // the locals bound around the subterm
}

func (sc rscope) with(xs ...*kernel.Expr) rscope {
	sc.ctx = append(slices.Clone(sc.ctx), xs...)
	return sc
}

// rewrite replaces the recursive calls in t.
func (rw *rewriter) rewrite(t *kernel.Expr, sc rscope) *kernel.Expr {
	if !t.HasFVar() {
		return t
	}
	switch t.Kind() {
	case kernel.KFVar:
		if o, ok := rw.c.recOccs[t.ID()]; ok {
			fail(o.pos, "cannot prove termination of %s: it is used here without its arguments", o.obj.Name)
		}
		return t
	case kernel.KApp:
		f, args := kernel.AppArgs(t)
		if f.Kind() == kernel.KFVar {
			if o, ok := rw.c.recOccs[f.ID()]; ok {
				return rw.call(rw, o, args, sc)
			}
		}
		if r := rw.cases(f, args, sc); r != nil {
			return r
		}
		f = rw.rewrite(f, sc)
		out := make([]*kernel.Expr, len(args))
		for i, a := range args {
			out[i] = rw.rewrite(a, sc)
		}
		return kernel.App(f, out...)
	case kernel.KLam, kernel.KPi:
		x := kernel.NewLocal(t.Name(), t.Info(), rw.rewrite(t.Type(), sc))
		body := rw.rewrite(kernel.Instantiate(t.Body(), x), sc.with(x))
		if t.Kind() == kernel.KLam {
			return kernel.LamOver([]*kernel.Expr{x}, body)
		}
		return kernel.PiOver([]*kernel.Expr{x}, body)
	case kernel.KLet:
		x := kernel.NewLetFVar(t.Name(), rw.rewrite(t.Type(), sc), rw.rewrite(t.Value(), sc))
		return kernel.LamOver([]*kernel.Expr{x}, rw.rewrite(kernel.Instantiate(t.Body(), x), sc.with(x)))
	case kernel.KProj:
		return kernel.Proj(t.ConstName(), t.Index(), rw.rewrite(t.Arg(), sc))
	}
	return t
}

// fail aborts an attempt at compiling recursion.
func fail(pos syntax.Pos, format string, args ...any) {
	panic(&termination{pos, fmt.Sprintf(format, args...)})
}

// cases rewrites T.CasesOn(params, motive, indices, z, minors…)(extra…)
// where z is a local that some of the tracking locals mention: the motive
// generalizes those locals too, and each case sees them, and the values
// of the parameters, at its constructor. It returns nil for other terms.
func (rw *rewriter) cases(f *kernel.Expr, args []*kernel.Expr, sc rscope) *kernel.Expr {
	if f.Kind() != kernel.KConst || f.ConstName().Last() != "CasesOn" {
		return nil
	}
	tname := f.ConstName().Prefix()
	d, ok := rw.c.env.Lookup(tname)
	if !ok {
		return nil
	}
	ii, ok := d.Inductive()
	if !ok {
		return nil
	}
	cd, _ := rw.c.env.Lookup(f.ConstName())
	large := len(cd.LevelParams()) > len(d.LevelParams())
	np, ni, nc := ii.NumParams, ii.NumIndices, len(ii.Ctors)
	if len(args) < np+2+ni+nc {
		return nil
	}
	z := args[np+1+ni]
	idx := args[np+1 : np+1+ni]
	if z.Kind() != kernel.KFVar || z.Value() != nil {
		return nil
	}
	from := []*kernel.Expr{z}
	for _, i := range idx {
		if i.Kind() != kernel.KFVar || i.Value() != nil || slices.Contains(from, i) {
			return nil
		}
		from = append(from, i)
	}
	ids := map[uint64]bool{}
	for _, x := range from {
		ids[x.ID()] = true
	}
	var gens, kept []*kernel.Expr
	for _, b := range sc.tracked {
		if mentionsAny(b.Type(), ids) {
			gens = append(gens, b)
		} else {
			kept = append(kept, b)
		}
	}
	if len(gens) == 0 {
		return nil
	}
	// The CasesOn's own extra arguments, the locals that its motive
	// generalizes, come first: the tracking locals may mention them.
	extra := args[np+2+ni+nc:]
	var extraLocals []*kernel.Expr
	for _, x := range extra {
		if x.Kind() == kernel.KFVar && x.Value() == nil {
			extraLocals = append(extraLocals, x)
		} else {
			extraLocals = append(extraLocals, kernel.NewLocal("_", kernel.BDefault, x)) // matches nothing
		}
	}
	// at returns the tracking locals generalized, at the indices is and
	// value v, after the extra locals ds.
	at := func(is []*kernel.Expr, v *kernel.Expr, ds []*kernel.Expr) []*kernel.Expr {
		var out []*kernel.Expr
		src := append(slices.Clone(from), extraLocals...)
		dst := append(append([]*kernel.Expr{v}, is...), ds...)
		for _, g := range gens {
			out = append(out, kernel.NewLocal(g.Name(), kernel.BDefault, replace(g.Type(), src, dst)))
		}
		return out
	}
	tls := f.Levels()
	if large {
		tls = tls[1:]
	}
	params := args[:np]
	tconst := kernel.Const(tname, tls...)
	ts, _ := open(instantiatePis(rw.e.typeOfConst(tconst), params), ni)
	is := fresh(ts, kernel.BDefault)
	y := kernel.NewLocal(z.Name(), kernel.BDefault, kernel.App(tconst, append(slices.Clone(params), is...)...))
	ds, rest := open(headBeta(args[np], append(slices.Clone(is), y)), len(extra))
	if len(ds) != len(extra) {
		return nil
	}
	gy := at(is, y, ds)
	nbody := kernel.PiOver(ds, kernel.PiOver(gy, rest))
	nmotive := kernel.LamOver(append(is, y), nbody)
	nf := f
	if large {
		level := rw.e.sortLevel(&syntax.Name{}, nbody, rw.e.inferType(syntax.NoPos, nbody))
		nf = kernel.Const(f.ConstName(), append([]*kernel.Level{level}, tls...)...)
	}

	var minors []*kernel.Expr
	for ci, c := range ii.Ctors {
		ct := instantiatePis(rw.e.typeOfConst(kernel.Const(c, tls...)), params)
		fields, res := open(ct, -1)
		// Keep the names that the case gave its fields.
		minor := args[np+2+ni+ci]
		for k := range fields {
			if minor.Kind() != kernel.KLam {
				break
			}
			if n := minor.Name(); n != fields[k].Name() {
				nf := kernel.NewLocal(n, fields[k].Info(), fields[k].Type())
				for q := k + 1; q < len(fields); q++ {
					fields[q] = kernel.NewLocal(fields[q].Name(), fields[q].Info(), replace(fields[q].Type(), fields[k:k+1], []*kernel.Expr{nf}))
				}
				res = replace(res, fields[k:k+1], []*kernel.Expr{nf})
				fields[k] = nf
			}
			minor = minor.Body()
		}
		_, rargs := kernel.AppArgs(res)
		ctorApp := kernel.App(kernel.Const(c, tls...), append(slices.Clone(params), fields...)...)
		// The case's own generalized locals, then the tracking ones.
		dc, _ := open(headBeta(args[np], append(slices.Clone(rargs[np:]), ctorApp)), len(extra))
		if len(dc) != len(extra) {
			return nil
		}
		gc := at(rargs[np:], ctorApp, dc)
		body := headBeta(headBeta(args[np+2+ni+ci], fields), dc)
		sub := rscope{tracked: append(slices.Clone(kept), gc...), ctx: append(append(append(slices.Clone(sc.ctx), fields...), dc...), gc...)}
		src := append(slices.Clone(from), extraLocals...)
		dst := append(append([]*kernel.Expr{ctorApp}, rargs[np:]...), dc...)
		for _, v := range sc.cur {
			sub.cur = append(sub.cur, replace(v, src, dst))
		}
		minors = append(minors, kernel.LamOver(append(append(fields, dc...), gc...), rw.rewrite(body, sub)))
	}
	out := append(append(slices.Clone(params), nmotive), args[np+1:np+2+ni]...)
	out = append(out, minors...)
	for _, a := range extra {
		out = append(out, rw.rewrite(a, sc))
	}
	out = append(out, gens...)
	return kernel.App(nf, out...)
}
