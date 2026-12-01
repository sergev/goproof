package kernel

// whnfCore reduces e to weak head normal form without unfolding
// definitions: β, ζ (let), let-bound free variables, projections, and
// eliminators (spec §8.3).
func (c *checker) whnfCore(e *Expr) *Expr {
	if r, ok := c.whnfCoreCache[e]; ok {
		return r
	}
	start := e
	for {
		switch e.kind {
		case KFVar:
			if e.val != nil {
				e = e.val
				continue
			}
		case KLet:
			e = instantiate1(e.body, e.val)
			continue
		case KProj:
			if r := c.reduceProj(e); r != nil {
				e = r
				continue
			}
		case KApp:
			f, args := appArgs(e)
			if g := c.whnfCore(f); g != f {
				e = App(g, args...)
				f = g
			}
			if f.kind == KLam {
				n := 0
				for f.kind == KLam && n < len(args) {
					f = f.body
					n++
				}
				e = App(instantiateRev(f, args[:n]), args[n:]...)
				continue
			}
			if r := c.reduceElim(e); r != nil {
				e = r
				continue
			}
		}
		c.whnfCoreCache[start] = e
		return e
	}
}

// whnf reduces e to weak head normal form, unfolding definitions and
// computing on natural number literals.
func (c *checker) whnf(e *Expr) *Expr {
	if r, ok := c.whnfCache[e]; ok {
		return r
	}
	start := e
	for {
		e = c.whnfCore(e)
		if r := c.reduceNat(e); r != nil {
			e = r
			continue
		}
		if r := c.unfold(e); r != nil {
			e = r
			continue
		}
		c.whnfCache[start] = e
		return e
	}
}

// unfold unfolds the definition at the head of e by one step, or returns
// nil. Theorems are never unfolded (spec §8.2).
func (c *checker) unfold(e *Expr) *Expr {
	f, args := appArgs(e)
	if f.kind != KConst {
		return nil
	}
	d := c.env.decls[f.cname]
	if d == nil || d.kind != DDef || len(f.levels) != len(d.lparams) {
		return nil
	}
	return App(instantiateLevelParams(d.val, d.lparams, f.levels), args...)
}

// reduceFull returns the normal form of e: weak head normal form,
// recursively under binders and in arguments. It is used by #reduce.
func (c *checker) reduceFull(e *Expr) *Expr {
	e = c.whnf(e)
	switch e.kind {
	case KApp:
		f, args := appArgs(e)
		out := make([]*Expr, len(args))
		for i, a := range args {
			out[i] = c.reduceFull(a)
		}
		return App(c.reduceFull(f), out...)
	case KLam, KPi:
		x := NewFVar(e.name, c.reduceFull(e.ty))
		x.binfo = e.binfo
		body := c.reduceFull(instantiate1(e.body, x))
		return bindOver(e.kind, []*Expr{x}, body)
	case KProj:
		return Proj(e.cname, e.idx, c.reduceFull(e.arg))
	}
	return e
}

// Reduce returns the normal form of e in env, for #reduce (spec §6.11).
// It checks e first.
func (env *Env) Reduce(e *Expr) (r *Expr, err error) {
	defer catch(&err)
	c := newChecker(env, Name{}, nil)
	c.lparams = collectLevelParams(e)
	c.checkClosed(e)
	c.infer(e)
	return c.reduceFull(e), nil
}

// Infer returns the type of e in env, for #check (spec §6.11).
func (env *Env) Infer(e *Expr) (t *Expr, err error) {
	defer catch(&err)
	c := newChecker(env, Name{}, nil)
	c.lparams = collectLevelParams(e)
	c.checkClosed(e)
	return c.infer(e), nil
}

// collectLevelParams returns the level parameters occurring in e.
func collectLevelParams(e *Expr) []string {
	var out []string
	var add func(l *Level)
	add = func(l *Level) {
		switch l.kind {
		case lSucc:
			add(l.a)
		case lMax, lIMax:
			add(l.a)
			add(l.b)
		case lParam:
			for _, p := range out {
				if p == l.name {
					return
				}
			}
			out = append(out, l.name)
		}
	}
	replace(e, func(e *Expr, _ int) (*Expr, bool) {
		switch {
		case !e.hasLParam:
			return e, true
		case e.kind == KSort:
			add(e.level)
			return e, true
		case e.kind == KConst:
			for _, l := range e.levels {
				add(l)
			}
			return e, true
		}
		return nil, false
	})
	return out
}

// reduceProj reduces a projection of a constructor application. Implemented
// in T12.
func (c *checker) reduceProj(e *Expr) *Expr { return nil }

// reduceElim reduces an eliminator or quotient primitive applied to a
// constructor, or returns nil.
func (c *checker) reduceElim(e *Expr) *Expr {
	f, args := appArgs(e)
	if f.kind != KConst {
		return nil
	}
	d := c.env.decls[f.cname]
	if d == nil {
		return nil
	}
	switch d.kind {
	case DRec:
		return c.reduceRec(d, f, args)
	case DQuot:
		return c.reduceQuot(d, args)
	}
	return nil
}

// reduceQuot reduces Quot.Lift and Quot.Ind. Implemented in T13.
func (c *checker) reduceQuot(d *Decl, args []*Expr) *Expr { return nil }
