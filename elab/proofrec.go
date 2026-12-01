package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// Recursion on proofs (§6.9). An inductive predicate eliminates only into
// Prop, so it has no Below, which would be a Prop computed by recursion,
// and no BRecOn. A theorem that recurses on a proof of it is compiled
// through T.Rec directly: each case is the body with the proof replaced by
// the constructor and reduced, and a recursive call on a recursive field
// of the case becomes the eliminator's induction hypothesis for it.

// proofRecursion compiles s.rs through the eliminator, and adds them.
func (s *structural) proofRecursion() bool {
	c := s.c
	byType := make([]*recMember, len(s.group))
	for _, r := range s.rs {
		if byType[r.typ] != nil {
			fail(c.firstCall(r), "cannot prove termination of %s: %s and %s both recurse on proofs of %s", r.di.obj.Name, byType[r.typ].di.obj.Name, r.di.obj.Name, s.group[r.typ].Last())
		}
		byType[r.typ] = r
	}
	rn := s.group[0].Append("Rec")
	ls := s.tf.Levels()
	rd, _ := c.env.Lookup(rn)
	d, _ := c.env.Lookup(s.group[0])
	if len(rd.LevelParams()) > len(d.LevelParams()) {
		ls = append([]*kernel.Level{kernel.LZero()}, ls...)
	}
	for _, r := range s.rs {
		ri, _ := c.env.Lookup(s.group[r.typ].Append("Rec"))
		ty := instantiatePis(kernel.InstantiateLevelParams(ri.Type(), ri.LevelParams(), ls), s.params)
		args := slices.Clone(s.params)
		var motives []*kernel.Expr
		for j := range s.group {
			bs, _ := open(ty.Type(), -1)
			var body *kernel.Expr
			if m := byType[j]; m != nil {
				body, _ = s.result(m, bs[:len(bs)-1], bs[len(bs)-1])
			} else {
				body = preludeConst("True")
			}
			mt := kernel.LamOver(bs, body)
			motives = append(motives, mt)
			args = append(args, mt)
			ty = kernel.Instantiate(ty.Body(), mt)
		}
		for j, tn := range s.group {
			td, _ := c.env.Lookup(tn)
			tii, _ := td.Inductive()
			for _, ctor := range tii.Ctors {
				cd, _ := c.env.Lookup(ctor)
				ci, _ := cd.Ctor()
				fields, rest := open(ty.Type(), ci.NumFields)
				ihs, _ := open(rest, -1)
				var minor *kernel.Expr
				if m := byType[j]; m != nil {
					minor = s.proofCase(m, ctor, fields, ihs, byType)
				} else {
					minor = kernel.LamOver(append(fields, ihs...), preludeConst("True.Intro"))
				}
				args = append(args, minor)
				ty = kernel.Instantiate(ty.Body(), minor)
			}
		}
		x := r.bs[r.k]
		val := kernel.App(kernel.Const(ri.Name(), ls...), append(append(args, r.is...), x)...)
		val = kernel.LamOver(r.bs, kernel.App(val, r.others...))
		typ := kernel.PiOver(r.bs, r.res)
		pos := r.di.obj.Pos
		if !r.e.protect(func() {
			r.e.closed(pos, typ, val)
			r.e.add(pos, c.env.AddTheorem(r.di.obj.KName, r.lps, typ, val))
		}) {
			return false
		}
	}
	return true
}

// proofCase returns the minor premise of the eliminator for constructor
// ctor, for the member r: λ(fields, ihs). λ(others). r's body at
// ctor(fields), with the recursive calls on the fields replaced by ihs.
func (s *structural) proofCase(r *recMember, ctor kernel.Name, fields, ihs []*kernel.Expr, byType []*recMember) *kernel.Expr {
	c, e := s.c, s.e
	ctorApp := kernel.App(kernel.Const(ctor, s.tf.Levels()...), append(slices.Clone(s.params), fields...)...)
	_, rargs := kernel.AppArgs(e.inferType(syntax.NoPos, ctorApp))
	cidx := rargs[len(s.params):]
	_, others := s.result(r, cidx, ctorApp)
	from := append(append(slices.Clone(r.is), r.bs[r.k]), r.others...)
	to := append(append(slices.Clone(cidx), ctorApp), others...)
	body := replace(r.body, from, to)
	body, err := e.tc.WHNF(body)
	if err != nil {
		e.kernelError(r.di.obj.Pos, err)
	}
	// The recursive fields, in order, with their induction hypotheses.
	ihOf := map[uint64]*kernel.Expr{}
	k := 0
	for _, f := range fields {
		h, _, fargs := fieldHead(f.Type())
		if !slices.Contains(s.group, h) || len(fargs) < len(s.params) || !slices.EqualFunc(fargs[:len(s.params)], s.params, kernel.Equal) {
			continue
		}
		if k < len(ihs) {
			ihOf[f.ID()] = ihs[k]
		}
		k++
	}
	body = mapExpr(body, map[*kernel.Expr]*kernel.Expr{}, func(t *kernel.Expr) *kernel.Expr {
		f, args := kernel.AppArgs(t)
		if f.Kind() != kernel.KFVar {
			return nil
		}
		o, ok := c.recOccs[f.ID()]
		if !ok {
			return nil
		}
		callee := s.member[o.obj]
		if callee == nil {
			for _, m := range s.rs {
				if m.di.obj == o.obj {
					callee = m
				}
			}
		}
		if callee == nil || len(args) < len(callee.bs) {
			fail(o.pos, "cannot prove termination of %s: this call is not applied to all its arguments", r.di.obj.Name)
		}
		a := args[callee.k]
		ah, aargs := kernel.AppArgs(a)
		ih := ihOf[ah.ID()]
		if ah.Kind() != kernel.KFVar || ih == nil || byType[callee.typ] != callee {
			fail(o.pos, "cannot prove termination of %s: a recursive call on a proof must be on a subproof of the case, a recursive field of its constructor (§6.9)", r.di.obj.Name)
		}
		var rest []*kernel.Expr
		for _, oth := range callee.others {
			rest = append(rest, args[slices.Index(callee.bs, oth)])
		}
		return kernel.App(kernel.App(ih, aargs...), append(rest, args[len(callee.bs):]...)...)
	}, nil)
	return kernel.LamOver(append(append(slices.Clone(fields), ihs...), others...), body)
}
