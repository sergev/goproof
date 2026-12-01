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
	t := instantiateLevelParams(ctor.ty, ctor.lparams, f.levels)
	for _, a := range args {
		t = c.ensurePi(t, e)
		t = instantiate1(t.body, a)
	}
	for j := range e.idx {
		t = c.ensurePi(t, e)
		t = instantiate1(t.body, Proj(e.cname, j, e.arg))
	}
	field := c.ensurePi(t, e).ty
	if c.isPropType(st) && !c.isPropType(field) {
		c.fail("projection of data out of a proof", e)
	}
	return field
}

// isPropType reports whether the type t is in Prop.
func (c *checker) isPropType(t *Expr) bool {
	s := c.whnf(c.inferOnly(t))
	return s.kind == KSort && s.level.kind == lZero
}

// reduceProj reduces a projection of a constructor application.
func (c *checker) reduceProj(e *Expr) *Expr {
	a := c.whnf(e.arg)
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
	if f.kind != KConst || f.cname != ri.induct || c.isPropType(t) {
		return major
	}
	ctor := c.env.decls[ii.ctors[0]]
	fields := make([]*Expr, ctor.ctor.nfields)
	for i := range fields {
		fields[i] = Proj(ri.induct, i, major)
	}
	return App(App(Const(ii.ctors[0], f.levels...), args...), fields...)
}
