package kernel

type eqKey struct{ a, b *Expr }

// isDefEq reports whether a and b are definitionally equal (spec §8.3).
func (c *checker) isDefEq(a, b *Expr) bool {
	if a == b || exprEqual(a, b) {
		return true
	}
	key := eqKey{a, b}
	if r, ok := c.eqCache.get(key); ok {
		return r
	}
	c.step()
	r := c.isDefEqCore(a, b)
	c.eqCache.put(key, r)
	c.eqCache.put(eqKey{b, a}, r)
	return r
}

type tribool uint8

const (
	unknown tribool = iota
	no
	yes
)

func boolTri(b bool) tribool {
	if b {
		return yes
	}
	return no
}

func (c *checker) isDefEqCore(t, s *Expr) bool {
	if r := c.quickDefEq(t, s); r != unknown {
		return r == yes
	}
	if r := c.proofIrrelEq(t, s); r != unknown {
		return r == yes
	}
	t, s = c.whnfCore(t), c.whnfCore(s)
	if r := c.quickDefEq(t, s); r != unknown {
		return r == yes
	}
	t, s, r := c.lazyDelta(t, s)
	if r != unknown {
		return r == yes
	}
	switch {
	case t.kind == KConst && s.kind == KConst:
		if t.cname == s.cname && levelsEquiv(t.levels, s.levels) {
			return true
		}
	case t.kind == KFVar && s.kind == KFVar:
		if t.id == s.id {
			return true
		}
	case t.kind == KProj && s.kind == KProj:
		if t.idx == s.idx && c.isDefEq(t.arg, s.arg) {
			return true
		}
	}
	if c.isDefEqApp(t, s) {
		return true
	}
	if c.tryEta(t, s) || c.tryEta(s, t) {
		return true
	}
	if c.tryEtaStruct(t, s) || c.tryEtaStruct(s, t) {
		return true
	}
	if c.env.strReady {
		if t.kind == KStrLit && s.kind != KStrLit {
			return c.isDefEq(strLitToCtor(t), s)
		}
		if s.kind == KStrLit && t.kind != KStrLit {
			return c.isDefEq(t, strLitToCtor(s))
		}
	}
	if c.env.natReady {
		if t.kind == KNatLit && s.kind != KNatLit {
			return c.natLitEq(t, s)
		}
		if s.kind == KNatLit && t.kind != KNatLit {
			return c.natLitEq(s, t)
		}
	}
	return false
}

// natLitEq compares a literal with a term in constructor form, Zero or
// Succ x, without folding Succ back into a literal.
func (c *checker) natLitEq(lit, s *Expr) bool {
	switch {
	case s.kind == KConst && s.cname == natZero:
		return lit.nat.Sign() == 0
	case s.kind == KApp && s.fn.kind == KConst && s.fn.cname == natSucc:
		return lit.nat.Sign() > 0 && c.isDefEq(natLitToCtor(lit).arg, s.arg)
	}
	return false
}

// quickDefEq decides the cases that need no reduction.
func (c *checker) quickDefEq(t, s *Expr) tribool {
	if exprEqual(t, s) {
		return yes
	}
	switch {
	case t.kind == KLam && s.kind == KLam, t.kind == KPi && s.kind == KPi:
		return boolTri(c.isDefEqBinders(t, s))
	case t.kind == KSort && s.kind == KSort:
		return boolTri(levelEquiv(t.level, s.level))
	case t.kind == KNatLit && s.kind == KNatLit:
		return boolTri(t.nat.Cmp(s.nat) == 0)
	case t.kind == KStrLit && s.kind == KStrLit:
		return boolTri(t.str == s.str)
	}
	return unknown
}

// isDefEqBinders compares two λs or two Πs, binder by binder.
func (c *checker) isDefEqBinders(t, s *Expr) bool {
	var fvars []*Expr
	k := t.kind
	for t.kind == k && s.kind == k {
		dt := instantiateRev(t.ty, fvars)
		if ds := instantiateRev(s.ty, fvars); !c.isDefEq(dt, ds) {
			return false
		}
		fvars = append(fvars, NewFVar(t.name, dt))
		t, s = t.body, s.body
	}
	return c.isDefEq(instantiateRev(t, fvars), instantiateRev(s, fvars))
}

// proofIrrelEq: any two proofs of the same proposition are equal.
func (c *checker) proofIrrelEq(t, s *Expr) tribool {
	tt := c.inferOnly(t)
	if !c.isProp(tt) {
		return unknown
	}
	return boolTri(c.isDefEq(tt, c.inferOnly(s)))
}

// isProp reports whether the type t is a proposition.
func (c *checker) isProp(t *Expr) bool {
	s := c.whnf(c.inferOnly(t))
	return s.kind == KSort && s.level.kind == lZero
}

// defHead returns the definition at the head of e, or nil.
func (c *checker) defHead(e *Expr) *Decl {
	f := appFn(e)
	if f.kind != KConst {
		return nil
	}
	if d := c.env.decls[f.cname]; d != nil && d.kind == DDef {
		return d
	}
	return nil
}

// lazyDelta unfolds definitions in t and s step by step, the one of
// greater height first, until the comparison is decided or neither head
// can be unfolded.
func (c *checker) lazyDelta(t, s *Expr) (*Expr, *Expr, tribool) {
	for {
		if r := c.reduceNat(t); r != nil {
			t = r
		}
		if r := c.reduceNat(s); r != nil {
			s = r
		}
		if r := c.quickDefEq(t, s); r != unknown {
			return t, s, r
		}
		dt, ds := c.defHead(t), c.defHead(s)
		switch {
		case dt == nil && ds == nil:
			return t, s, unknown
		case ds == nil || (dt != nil && dt.height > ds.height):
			t = c.whnfCore(c.unfold(t))
		case dt == nil || ds.height > dt.height:
			s = c.whnfCore(c.unfold(s))
		default:
			// Same height: with the same head, compare the arguments
			// before unfolding.
			if dt == ds && t.kind == KApp && s.kind == KApp &&
				levelsEquiv(appFn(t).levels, appFn(s).levels) && c.isDefEqArgs(t, s) {
				return t, s, yes
			}
			t = c.whnfCore(c.unfold(t))
			s = c.whnfCore(c.unfold(s))
		}
		if r := c.quickDefEq(t, s); r != unknown {
			return t, s, r
		}
	}
}

// isDefEqApp compares applications with equal heads and equal arguments.
func (c *checker) isDefEqApp(t, s *Expr) bool {
	return t.kind == KApp && s.kind == KApp && c.isDefEq(appFn(t), appFn(s)) && c.isDefEqArgs(t, s)
}

func (c *checker) isDefEqArgs(t, s *Expr) bool {
	_, ta := appArgs(t)
	_, sa := appArgs(s)
	if len(ta) != len(sa) {
		return false
	}
	for i := range ta {
		if !c.isDefEq(ta[i], sa[i]) {
			return false
		}
	}
	return true
}

// tryEta compares a λ t with s by η-expanding s to λx. s x.
func (c *checker) tryEta(t, s *Expr) bool {
	if t.kind != KLam || s.kind == KLam {
		return false
	}
	st := c.whnf(c.inferOnly(s))
	if st.kind != KPi {
		return false
	}
	return c.isDefEq(t, Lam(st.name, st.binfo, st.ty, App(liftLoose(s, 0, 1), BVar(0))))
}

func levelsEquiv(a, b []*Level) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !levelEquiv(a[i], b[i]) {
			return false
		}
	}
	return true
}
