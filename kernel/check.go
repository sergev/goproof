package kernel

// checker infers types for one declaration. It has two modes: checking,
// which verifies every subterm, and infer-only, which trusts that the term
// is well-typed and only computes its type.
type checker struct {
	env     *Env
	decl    Name
	lparams []string

	inferCache    [2]cache[*Expr, *Expr] // [0]: infer-only, [1]: checking
	whnfCoreCache cache[*Expr, *Expr]
	whnfCache     cache[*Expr, *Expr]
	eqCache       cache[eqKey, bool]
	noNatOps      bool // tests only: unfold Nat operations instead of computing
	steps         uint64
	limit         uint64          // if not 0, the steps after which to stop (ReduceBounded)
	unfoldCache   map[*Expr]*Expr // the value of each constant term unfolded
}

// errLimit stops a reduction that ReduceBounded bounds.
var errLimit = &Error{Msg: "reduction step limit"}

// interruptPeriod is the number of steps between calls of the interrupt.
const interruptPeriod = 4096

// step counts a step of reduction or comparison, and calls the
// environment's interrupt every interruptPeriod steps.
func (c *checker) step() {
	c.steps++
	if c.limit != 0 && c.steps > c.limit {
		panic(errLimit)
	}
	if c.steps%interruptPeriod != 0 || c.env.interrupt == nil {
		return
	}
	if err := c.env.interrupt(); err != nil {
		panic(&Error{Decl: c.decl, Msg: err.Error(), Cause: err})
	}
}

func newChecker(env *Env, decl Name, lparams []string) *checker {
	return &checker{
		env: env, decl: decl, lparams: lparams,
		inferCache:    [2]cache[*Expr, *Expr]{newCache[*Expr, *Expr](), newCache[*Expr, *Expr]()},
		whnfCoreCache: newCache[*Expr, *Expr](),
		whnfCache:     newCache[*Expr, *Expr](),
		eqCache:       newCache[eqKey, bool](),
	}
}

// maxCache bounds the entries of a generation of a checker's caches.
// They are keyed by terms, which reduction makes afresh at each step, so
// past this a new generation starts rather than keep every intermediate
// term alive; the entries in use carry over.
const maxCache = 1 << 16

// boundCaches starts a new generation of the caches when they are full.
func (c *checker) boundCaches() {
	if c.whnfCache.len()+c.whnfCoreCache.len()+c.inferCache[0].len()+c.inferCache[1].len()+c.eqCache.len() < maxCache {
		return
	}
	c.inferCache[0].age()
	c.inferCache[1].age()
	c.whnfCoreCache.age()
	c.whnfCache.age()
	c.eqCache.age()
}

// infer returns the type of e, checking that e is well-typed.
func (c *checker) infer(e *Expr) *Expr { return c.inferType(e, true) }

// inferOnly returns the type of e, assuming e is well-typed.
func (c *checker) inferOnly(e *Expr) *Expr { return c.inferType(e, false) }

func (c *checker) inferType(e *Expr, check bool) *Expr {
	mode := 0
	if check {
		mode = 1
	}
	if t, ok := c.inferCache[mode].get(e); ok {
		return t
	}
	var t *Expr
	switch e.kind {
	case KBVar:
		c.fail("loose bound variable", e)
	case KFVar:
		t = e.ty
	case KSort:
		if check {
			c.checkLevel(e.level, e)
		}
		t = Sort(LSucc(e.level))
	case KConst:
		t = c.inferConst(e, check)
	case KApp:
		t = c.inferApp(e, check)
	case KLam:
		t = c.inferLam(e, check)
	case KPi:
		t = Sort(c.inferPi(e, check))
	case KLet:
		t = c.inferLet(e, check)
	case KNatLit:
		t = c.inferNatLit(e)
	case KStrLit:
		t = c.inferStrLit(e)
	case KProj:
		t = c.inferProj(e, check)
	}
	c.inferCache[mode].put(e, t)
	return t
}

func (c *checker) checkLevel(l *Level, e *Expr) {
	if p, ok := undeclaredParam(l, c.lparams); ok {
		c.fail("undeclared level parameter "+p, e)
	}
}

func (c *checker) inferConst(e *Expr, check bool) *Expr {
	d, ok := c.env.decls[e.cname]
	if !ok {
		c.fail("unknown constant", e)
	}
	if len(e.levels) != len(d.lparams) {
		c.failf(e, "constant expects %d level arguments, got %d", len(d.lparams), len(e.levels))
	}
	if check {
		for _, l := range e.levels {
			c.checkLevel(l, e)
		}
	}
	return instantiateLevelParams(d.ty, d.lparams, e.levels)
}

func (c *checker) inferApp(e *Expr, check bool) *Expr {
	f, args := appArgs(e)
	ft := c.inferType(f, check)
	j := 0 // args[:j] are substituted into ft
	for i, a := range args {
		if ft.kind != KPi {
			ft = c.ensurePi(instantiateRev(ft, args[j:i]), e)
			j = i
		}
		if check {
			dom := instantiateRev(ft.ty, args[j:i])
			if at := c.infer(a); !c.isDefEq(at, dom) {
				c.failMismatch("argument has the wrong type", a, dom, at)
			}
		}
		ft = ft.body
	}
	return instantiateRev(ft, args[j:])
}

// openBinders replaces the leading binders of kind k in e by free variables,
// checking their domains are types. It returns the variables, the domain
// sorts, and the body.
func (c *checker) openBinders(e *Expr, k ExprKind, check bool) ([]*Expr, []*Level, *Expr) {
	var fvars []*Expr
	var sorts []*Level
	for e.kind == k {
		dom := instantiateRev(e.ty, fvars)
		var s *Level
		if check || k == KPi {
			s = c.ensureSort(c.inferType(dom, check), dom)
		}
		x := NewFVar(e.name, dom)
		x.binfo = e.binfo
		fvars = append(fvars, x)
		sorts = append(sorts, s)
		e = e.body
	}
	return fvars, sorts, instantiateRev(e, fvars)
}

func (c *checker) inferLam(e *Expr, check bool) *Expr {
	fvars, _, body := c.openBinders(e, KLam, check)
	return piOver(fvars, c.inferType(body, check))
}

func (c *checker) inferPi(e *Expr, check bool) *Level {
	_, sorts, body := c.openBinders(e, KPi, check)
	r := c.ensureSort(c.inferType(body, check), body)
	for i := len(sorts) - 1; i >= 0; i-- {
		r = mkIMax(sorts[i], r)
	}
	return r
}

func (c *checker) inferLet(e *Expr, check bool) *Expr {
	if check {
		c.ensureSort(c.infer(e.ty), e.ty)
		if vt := c.infer(e.val); !c.isDefEq(vt, e.ty) {
			c.failMismatch("let value has the wrong type", e.val, e.ty, vt)
		}
	}
	x := NewLetFVar(e.name, e.ty, e.val)
	bt := c.inferType(instantiate1(e.body, x), check)
	return instantiate1(abstractFVars(bt, []*Expr{x}), e.val)
}

func (c *checker) inferNatLit(e *Expr) *Expr {
	if !c.env.natReady {
		c.fail("natural number literal before Nat is initialized", e)
	}
	return Const(natName)
}

// piOver returns Π(fvars). body.
func piOver(fvars []*Expr, body *Expr) *Expr {
	return bindOver(KPi, fvars, body)
}

// lamOver returns λ(fvars). body.
func lamOver(fvars []*Expr, body *Expr) *Expr {
	return bindOver(KLam, fvars, body)
}

func bindOver(k ExprKind, fvars []*Expr, body *Expr) *Expr {
	r := abstractFVars(body, fvars)
	for i := len(fvars) - 1; i >= 0; i-- {
		x := fvars[i]
		r = binder(k, x.name, x.binfo, abstractFVars(x.ty, fvars[:i]), r)
	}
	return r
}

// ensureSort returns the level of t, which must reduce to a sort.
func (c *checker) ensureSort(t, e *Expr) *Level {
	if t.kind != KSort {
		t = c.whnf(t)
	}
	if t.kind != KSort {
		c.failMismatch("not a type", e, nil, t)
	}
	return t.level
}

// ensurePi returns t reduced to a function type.
func (c *checker) ensurePi(t, e *Expr) *Expr {
	if t.kind != KPi {
		t = c.whnf(t)
	}
	if t.kind != KPi {
		c.failMismatch("not a function", e, nil, t)
	}
	return t
}
