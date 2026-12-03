package kernel

// Quotient kinds.
const (
	qType quotKind = iota
	qMk
	qLift
	qInd
)

var (
	eqName    = MkName("std/prelude", "Eq")
	eqRefl    = eqName.Append("Refl")
	quotName  = MkName("std/prelude", "Quot")
	quotMk    = quotName.Append("Mk")
	quotLift  = quotName.Append("Lift")
	quotInd   = quotName.Append("Ind")
	quotSound = quotName.Append("Sound")
)

// AddQuot adds the quotient primitives Quot, Quot.Mk, Quot.Lift, Quot.Ind,
// and the axiom Quot.Sound (spec §8.4, §8.7). Eq must already be declared,
// as in the prelude: Eq.{u} {A : Sort u} (a : A) : A → Prop, with Refl.
func (env *Env) AddQuot() (err error) {
	env.tail = nil
	defer catch(&err)
	c := newChecker(env, quotName, []string{"u"})
	for _, n := range []Name{quotName, quotMk, quotLift, quotInd, quotSound} {
		if _, ok := env.decls[n]; ok {
			c.decl = n
			c.fail("already declared", nil)
		}
	}
	u, v := LParam("u"), LParam("v")
	eq := func(l *Level, t, a, b *Expr) *Expr { return App(Const(eqName, l), t, a, b) }
	sortU := Sort(u)

	// Eq must have the expected type and a single constructor Refl.
	d := env.decls[eqName]
	wantEq := piK("A", BImplicit, sortU, func(a *Expr) *Expr {
		return piK("a", BDefault, a, func(*Expr) *Expr { return arrowK(a, Sort(LZero())) })
	})
	// Refl must have exactly this type: an extra field, such as one of
	// type False, would make Quot.Sound unsound.
	wantRefl := piK("A", BImplicit, sortU, func(a *Expr) *Expr {
		return piK("a", BImplicit, a, func(x *Expr) *Expr { return eq(u, a, x, x) })
	})
	ok := d != nil && d.kind == DInduct && len(d.lparams) == 1 && len(d.ind.ctors) == 1 &&
		d.ind.ctors[0] == eqRefl &&
		c.isDefEq(instantiateLevelParams(d.ty, d.lparams, []*Level{u}), wantEq)
	if ok {
		r := env.decls[eqRefl]
		ok = c.isDefEq(instantiateLevelParams(r.ty, r.lparams, []*Level{u}), wantRefl)
	}
	if !ok {
		c.fail("Eq must be declared before quotients, as Eq.{u} {A : Sort u} (a : A) : A → Prop with Refl : Eq a a", nil)
	}

	rel := func(a *Expr) *Expr { return arrowK(a, arrowK(a, Sort(LZero()))) }
	quot := func(a, r *Expr) *Expr { return App(Const(quotName, u), a, r) }
	mk := func(a, r, x *Expr) *Expr { return App(Const(quotMk, u), a, r, x) }
	// withAR builds Π{A : Sort u} {r : A → A → Prop}. body(A, r).
	withAR := func(rBinfo BinderInfo, body func(a, r *Expr) *Expr) *Expr {
		return piK("A", BImplicit, sortU, func(a *Expr) *Expr {
			return piK("r", rBinfo, rel(a), func(r *Expr) *Expr { return body(a, r) })
		})
	}

	decls := []struct {
		name    Name
		lparams []string
		kind    DeclKind
		quot    quotKind
		ty      *Expr
	}{
		{quotName, []string{"u"}, DQuot, qType,
			piK("A", BImplicit, sortU, func(a *Expr) *Expr { return arrowK(rel(a), sortU) })},
		{quotMk, []string{"u"}, DQuot, qMk,
			withAR(BDefault, func(a, r *Expr) *Expr {
				return piK("a", BDefault, a, func(x *Expr) *Expr { return quot(a, r) })
			})},
		{quotLift, []string{"u", "v"}, DQuot, qLift,
			withAR(BImplicit, func(a, r *Expr) *Expr {
				return piK("B", BImplicit, Sort(v), func(b *Expr) *Expr {
					return piK("f", BDefault, arrowK(a, b), func(f *Expr) *Expr {
						resp := piK("a", BDefault, a, func(x *Expr) *Expr {
							return piK("b", BDefault, a, func(y *Expr) *Expr {
								return arrowK(App(r, x, y), eq(v, b, App(f, x), App(f, y)))
							})
						})
						return arrowK(resp, arrowK(quot(a, r), b))
					})
				})
			})},
		{quotInd, []string{"u"}, DQuot, qInd,
			withAR(BImplicit, func(a, r *Expr) *Expr {
				return piK("B", BImplicit, arrowK(quot(a, r), Sort(LZero())), func(b *Expr) *Expr {
					m := piK("a", BDefault, a, func(x *Expr) *Expr { return App(b, mk(a, r, x)) })
					return piK("mk", BDefault, m, func(*Expr) *Expr {
						return piK("q", BDefault, quot(a, r), func(q *Expr) *Expr { return App(b, q) })
					})
				})
			})},
		{quotSound, []string{"u"}, DAxiom, 0,
			withAR(BImplicit, func(a, r *Expr) *Expr {
				return piK("a", BImplicit, a, func(x *Expr) *Expr {
					return piK("b", BImplicit, a, func(y *Expr) *Expr {
						return arrowK(App(r, x, y), eq(u, quot(a, r), mk(a, r, x), mk(a, r, y)))
					})
				})
			})},
	}
	for _, q := range decls {
		// The kernel built these types; checking them is a sanity check.
		qc := newChecker(env, q.name, q.lparams)
		qc.ensureSort(qc.infer(q.ty), q.ty)
		env.decls[q.name] = &Decl{kind: q.kind, name: q.name, lparams: q.lparams, ty: q.ty, quot: q.quot}
	}
	env.record(Record{Kind: RecQuot})
	return nil
}

func piK(name string, bi BinderInfo, ty *Expr, body func(x *Expr) *Expr) *Expr {
	x := NewFVar(name, ty)
	x.binfo = bi
	return piOver([]*Expr{x}, body(x))
}

// reduceQuot reduces Quot.Lift f h (Quot.Mk r a) to f a, and
// Quot.Ind mk (Quot.Mk r a) to mk a.
func (c *checker) reduceQuot(d *Decl, args []*Expr) *Expr {
	var qi, fi int
	switch d.quot {
	case qLift:
		qi, fi = 5, 3
	case qInd:
		qi, fi = 4, 3
	default:
		return nil
	}
	if len(args) <= qi {
		return nil
	}
	q := c.whnf(args[qi])
	qf, qargs := appArgs(q)
	if qf.kind != KConst || qf.cname != quotMk || len(qargs) != 3 {
		return nil
	}
	return App(App(args[fi], qargs[2]), args[qi+1:]...)
}
