package kernel

// whnfCore reduces e to weak head normal form without unfolding
// definitions: β, ζ (let), let-bound free variables, projections, and
// eliminators (spec §8.3). Every term passed through is cached with the
// result: a value reached by two paths, as through the shared tuples of
// BRecOn, is reduced once.
func (c *checker) whnfCore(e *Expr) *Expr {
	if r, ok := c.whnfCoreCache.get(e); ok {
		return r
	}
	seen := []*Expr{e}
	done := func(r *Expr) *Expr {
		for _, x := range seen {
			c.whnfCoreCache.put(x, r)
		}
		return r
	}
	for {
		if e != seen[len(seen)-1] {
			if r, ok := c.whnfCoreCache.get(e); ok {
				return done(r)
			}
			seen = append(seen, e)
		}
		c.step()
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
		return done(e)
	}
}

// whnf reduces e to weak head normal form, unfolding definitions and
// computing on natural number literals. As whnfCore, it caches every
// term passed through.
func (c *checker) whnf(e *Expr) *Expr {
	c.boundCaches()
	if r, ok := c.whnfCache.get(e); ok {
		return r
	}
	seen := []*Expr{e}
	done := func(r *Expr) *Expr {
		for _, x := range seen {
			c.whnfCache.put(x, r)
		}
		return r
	}
	for {
		if e != seen[len(seen)-1] {
			if r, ok := c.whnfCache.get(e); ok {
				return done(r)
			}
			seen = append(seen, e)
		}
		c.step()
		w := c.whnfCore(e)
		if w != e {
			if r, ok := c.whnfCache.get(w); ok {
				return done(r)
			}
			seen = append(seen, w)
			e = w
		}
		if r := c.reduceNat(e); r != nil {
			e = r
			continue
		}
		if r := c.unfold(e); r != nil {
			e = r
			continue
		}
		return done(e)
	}
}

// maxUnfoldCache bounds the entries of the checker's cache of unfolded
// constants, which then starts afresh, so that long reductions, which make
// constant terms anew, run in bounded memory.
const maxUnfoldCache = 4096

// unfold unfolds the definition at the head of e by one step, or returns
// nil. Theorems are not unfolded here (spec §8.3).
func (c *checker) unfold(e *Expr) *Expr {
	f, args := appArgs(e)
	if f.kind != KConst {
		return nil
	}
	d := c.env.decls[f.cname]
	if d == nil || d.kind != DDef || len(f.levels) != len(d.lparams) {
		return nil
	}
	if len(d.lparams) == 0 {
		return App(d.val, args...)
	}
	// The value at the levels of this constant, once per constant term.
	v, ok := c.unfoldCache[f]
	if !ok {
		v = instantiateLevelParams(d.val, d.lparams, f.levels)
		if c.unfoldCache == nil || len(c.unfoldCache) >= maxUnfoldCache {
			c.unfoldCache = map[*Expr]*Expr{}
		}
		c.unfoldCache[f] = v
	}
	return App(v, args...)
}

// reduceFull returns the normal form of e: weak head normal form,
// recursively under binders and in arguments. It is used by #reduce.
func (c *checker) reduceFull(e *Expr) *Expr {
	c.step() // whnf may hit its cache, while the result grows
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
