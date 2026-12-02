package kernel

// structInfo returns the type info of n if n is a structure: an inductive
// type with one constructor, no indices, and no recursion.
func (c *checker) structInfo(n Name) *indInfo {
	d := c.env.decls[n]
	if d == nil || d.kind != DInduct {
		return nil
	}
	ii := d.ind
	if len(ii.all) != 1 || len(ii.ctors) != 1 || ii.nindices != 0 || ii.isRec {
		return nil
	}
	return ii
}

// inferProj returns the type of field e.idx of the structure value e.arg.
func (c *checker) inferProj(e *Expr, check bool) *Expr {
	st := c.whnf(c.inferType(e.arg, check))
	f, args := appArgs(st)
	if f.kind != KConst || f.cname != e.cname {
		c.failMismatch("projection of a value that is not of the structure type", e, Const(e.cname), st)
	}
	ii := c.structInfo(e.cname)
	if ii == nil || len(args) != ii.nparams {
		c.fail("projection from a type that is not a structure", e)
	}
	ctor := c.env.decls[ii.ctors[0]]
	if e.idx < 0 || e.idx >= ctor.ctor.nfields {
		c.failf(e, "structure has %d fields, no field %d", ctor.ctor.nfields, e.idx+1)
	}
	field := c.projFieldType(ctor, f.levels, args, e)
	if c.isProp(st) && !c.isProp(field) {
		c.fail("projection of data out of a proof", e)
	}
	return field
}

// projFieldType returns the type of field e.idx of the constructor ctor
// at the levels ls, applied to the parameters args and the earlier fields
// of e.arg. If its type is a telescope of Π-types, the levels and the
// arguments are substituted at the field only, all at once; otherwise one
// by one, with whnf where needed.
func (c *checker) projFieldType(ctor *Decl, ls []*Level, args []*Expr, e *Expr) *Expr {
	n := len(args) + e.idx
	if t := ctor.ty; telescopeDepth(t, n+1) {
		u := t
		for range n {
			u = u.body
		}
		field := instantiateLevelParams(u.ty, ctor.lparams, ls)
		subst := make([]*Expr, 0, n)
		subst = append(subst, args...)
		for j := range e.idx {
			subst = append(subst, Proj(e.cname, j, e.arg))
		}
		return instantiateRev(field, subst)
	}
	t := instantiateLevelParams(ctor.ty, ctor.lparams, ls)
	for _, a := range args {
		t = c.ensurePi(t, e)
		t = instantiate1(t.body, a)
	}
	for j := range e.idx {
		t = c.ensurePi(t, e)
		t = instantiate1(t.body, Proj(e.cname, j, e.arg))
	}
	return c.ensurePi(t, e).ty
}

// telescopeDepth reports whether t has at least n Π-binders, syntactically.
func telescopeDepth(t *Expr, n int) bool {
	for range n {
		if t.kind != KPi {
			return false
		}
		t = t.body
	}
	return true
}

// reduceProj reduces a projection of a constructor application.
func (c *checker) reduceProj(e *Expr) *Expr {
	a := c.whnf(e.arg)
	if a.kind == KStrLit && c.env.strReady {
		a = strLitToCtor(a)
	}
	f, args := appArgs(a)
	if f.kind != KConst {
		return nil
	}
	d := c.env.decls[f.cname]
	if d == nil || d.kind != DCtor || d.ctor.induct != e.cname {
		return nil
	}
	if i := d.ctor.nparams + e.idx; i < len(args) {
		return args[i]
	}
	return nil
}

// tryEtaStruct compares s with t, a constructor application of a
// structure, field by field: s ≡ Mk(s.1, …, s.n) (structure η).
func (c *checker) tryEtaStruct(t, s *Expr) bool {
	f, args := appArgs(t)
	if f.kind != KConst {
		return false
	}
	d := c.env.decls[f.cname]
	if d == nil || d.kind != DCtor || c.structInfo(d.ctor.induct) == nil ||
		len(args) != d.ctor.nparams+d.ctor.nfields {
		return false
	}
	if !c.isDefEq(c.inferOnly(t), c.inferOnly(s)) {
		return false
	}
	for i := range d.ctor.nfields {
		if !c.isDefEq(args[d.ctor.nparams+i], Proj(d.ctor.induct, i, s)) {
			return false
		}
	}
	return true
}

// toCtorWhenStruct η-expands a value of a structure type that is not a
// proposition into its constructor applied to projections, so that an
// eliminator can reduce on it.
func (c *checker) toCtorWhenStruct(ri *recInfo, major *Expr) *Expr {
	ii := c.structInfo(ri.induct)
	if ii == nil {
		return major
	}
	if f := appFn(major); f.kind == KConst {
		if d := c.env.decls[f.cname]; d != nil && d.kind == DCtor {
			return major
		}
	}
	t := c.whnf(c.inferOnly(major))
	f, args := appArgs(t)
	if f.kind != KConst || f.cname != ri.induct || c.isProp(t) {
		return major
	}
	ctor := c.env.decls[ii.ctors[0]]
	fields := make([]*Expr, ctor.ctor.nfields)
	for i := range fields {
		fields[i] = Proj(ri.induct, i, major)
	}
	return App(App(Const(ii.ctors[0], f.levels...), args...), fields...)
}
