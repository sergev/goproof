package elab

import (
	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

// Decidable equality of structures (§6.7.3). After a structure S is
// added, the instance
//
//	S.DecidableEq : Π [params] [DecidableEq[A] for each type parameter A].
//	                DecidableEq[S(params)]
//
// decides a == b by the equations of the fields that are not proofs:
// simp's ctorEq proves a == b equivalent to them, through structure eta,
// and instance resolution decides them. If a field has no decidable
// equality, nothing is declared, and nothing is reported. The prelude's
// own structures have instances written by hand.

// derivedPriority is the priority of a derived instance: declared ones
// come first, and do not overlap with it.
const derivedPriority = 0

// deriveDecEq declares S.DecidableEq for a structure obj, if it can.
func (c *checker) deriveDecEq(obj *Object) {
	if obj.Kind != ObjStruct || obj.class || c.conf.Universe == nil || obj.Members["DecidableEq"] != nil {
		return
	}
	name := obj.KName.Append("DecidableEq")
	class := kernel.MkName(preludePath, "DecidableEq")
	if _, ok := c.env.Lookup(name); ok {
		return
	}
	if _, ok := c.env.Lookup(class); !ok {
		return
	}
	d, _ := c.env.Lookup(obj.KName)
	ii, ok := d.Inductive()
	if !ok || !ii.IsStruct {
		return
	}
	// Failures are not reported.
	diags := c.diags
	c.diags = diag.NewList(c.fset)
	defer func() { c.diags = diags }()

	lps := d.LevelParams()
	var ls []*kernel.Level
	for _, p := range lps {
		ls = append(ls, kernel.LParam(p))
	}
	e := c.newElab(lps)
	pos := obj.Pos
	var ty, val *kernel.Expr
	if !e.protect(func() { ty, val = e.decEqInstance(pos, d, ii, ls) }) || ty == nil {
		return
	}
	ts := e.finish(ty, val)
	if e.hasMeta(ts[0]) || e.hasMeta(ts[1]) || ts[0].HasFVar() || ts[1].HasFVar() {
		return
	}
	if err := c.env.AddDefinition(name, lps, ts[0], ts[1]); err != nil {
		if strict {
			panic(err)
		}
		return
	}
	inst := &Object{Kind: ObjInstance, Name: obj.Name + ".DecidableEq", KName: name, Pos: pos, Parent: obj, state: stateDone}
	if obj.Members == nil {
		obj.Members = map[string]*Object{}
	}
	obj.Members["DecidableEq"] = inst
	c.pkg.Instances = append(c.pkg.Instances, &Instance{Obj: inst, Class: class, Priority: derivedPriority})
}

// decEqInstance returns the type and value of S.DecidableEq, or nil.
func (e *elab) decEqInstance(pos syntax.Pos, d *kernel.Decl, ii kernel.InductiveInfo, ls []*kernel.Level) (*kernel.Expr, *kernel.Expr) {
	// The parameters, and an instance for each type among them.
	ty := kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), ls)
	var params, hyps []*kernel.Expr
	for range ii.NumParams {
		pi := e.whnf(pos, ty)
		x := kernel.NewLocal(pi.Name(), kernel.BImplicit, pi.Type())
		params = append(params, x)
		e.push(x.Name(), x)
		ty = kernel.Instantiate(pi.Body(), x)
		if u := typeLevel(e.whnf(pos, x.Type())); u != nil {
			h := kernel.NewLocal("inst", kernel.BInstImplicit, preludeApp("DecidableEq", []*kernel.Level{u}, x))
			hyps = append(hyps, h)
			e.push("", h)
		}
	}
	u := typeLevel(e.whnf(pos, ty))
	if u == nil {
		return nil, nil // a structure in Prop, or in Sort(u)
	}
	T := kernel.App(kernel.Const(d.Name(), ls...), params...)
	l := kernel.LSucc(u)

	// a == b, with a and b expanded by eta: Mk(params, a.0, …).
	a := kernel.NewLocal("a", kernel.BDefault, T)
	b := kernel.NewLocal("b", kernel.BDefault, T)
	e.push("a", a)
	e.push("b", b)
	cd, _ := e.c.env.Lookup(ii.Ctors[0])
	ci, _ := cd.Ctor()
	mk := kernel.App(kernel.Const(ii.Ctors[0], ls...), params...)
	expand := func(x *kernel.Expr) *kernel.Expr {
		r := mk
		for i := range ci.NumFields {
			r = kernel.App(r, kernel.Proj(d.Name(), i, x))
		}
		return r
	}
	eq := func(x, y *kernel.Expr) *kernel.Expr { return kernel.App(preludeConst("Eq", l), T, x, y) }
	s := &simpRun{e: e, pos: pos, rules: map[string][]simpRule{}, memo: map[*kernel.Expr]simpResult{}}
	q, iff := s.ctorEq(eq(expand(a), expand(b)))
	if q == nil {
		return nil, nil
	}
	r := &resolver{e: e, scope: e.scope, pos: pos}
	dq := r.resolve(kernel.App(preludeConst("Decidable"), q), 0)
	if dq == nil || r.ambiguous != "" {
		return nil, nil
	}
	decEq := kernel.LamOver([]*kernel.Expr{a, b},
		kernel.App(preludeConst("DecOfIff"), eq(a, b), q, e.instantiate(dq), iff))
	val := preludeApp("DecidableEq.Mk", []*kernel.Level{u}, T, decEq)
	xs := append(params, hyps...)
	return kernel.PiOver(xs, preludeApp("DecidableEq", []*kernel.Level{u}, T)), kernel.LamOver(xs, val)
}

// typeLevel returns u if t is Type(u), that is Sort(u + 1), or nil.
func typeLevel(t *kernel.Expr) *kernel.Level {
	if t.Kind() != kernel.KSort {
		return nil
	}
	base, n := t.SortLevel().Offset()
	if n == 0 {
		return nil
	}
	u := base
	for range n - 1 {
		u = kernel.LSucc(u)
	}
	return u
}

// preludeApp applies the prelude constant name, at levels ls, to args.
func preludeApp(name string, ls []*kernel.Level, args ...*kernel.Expr) *kernel.Expr {
	return kernel.App(preludeConst(name, ls...), args...)
}
