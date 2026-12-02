package elab

import (
	"fmt"
	"slices"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// Well-founded recursion (spec §6.9), compiled through WellFounded.Fix as
// Lean 4 does. The varying parameters of a member are packed into one
// value p, of nested PSigmas, ordered by the inverse image of the
// measure's order. The body becomes the function F of Fix, which takes p
// and ih, the results for the values below p: F takes p apart into the
// parameters with CasesOn, and each T.CasesOn in the body generalizes ih,
// so that at a recursive call ih is about the parameters as the cases
// have refined them. The call becomes ih(args, proof), where the proof
// that the measure decreases comes from the decreasing clause, or from a
// small default prover.

// measureExpr elaborates the measure of a decreasing clause. As a
// measure, {a, b, …} needs no expected type: it denotes nested pairs.
func (e *elab) measureExpr(x syntax.Expr) (*kernel.Expr, *kernel.Expr) {
	switch x := x.(type) {
	case *syntax.Paren:
		return e.measureExpr(x.X)
	case *syntax.CompositeLit:
		if x.Type == nil && len(x.Elems) >= 2 {
			var ts, tys []*kernel.Expr
			for _, el := range x.Elems {
				if el.Key != nil {
					e.fail(el.Key.Pos(), "a measure has no keys")
				}
				t, ty := e.measureExpr(el.Value)
				ts, tys = append(ts, t), append(tys, ty)
			}
			t, ty := ts[len(ts)-1], tys[len(tys)-1]
			for i := len(ts) - 2; i >= 0; i-- {
				u, v := e.typeLevel(x, tys[i]), e.typeLevel(x, ty)
				t = kernel.App(preludeConst("Prod.Mk", u, v), tys[i], ty, ts[i], t)
				ty = kernel.App(preludeConst("Prod", u, v), tys[i], ty)
			}
			return t, ty
		}
	}
	t, ty := e.elab(x, nil)
	return t, ty
}

// typeLevel returns u for a type ty in Type(u).
func (e *elab) typeLevel(x syntax.Node, ty *kernel.Expr) *kernel.Level {
	l := kernel.NormalizeLevel(e.instLevel(e.sortOf(x, ty)))
	if l.Kind() != kernel.LevelSucc {
		e.fail(x.Pos(), "a measure must be a value of a type, not of %s", e.str(kernel.Sort(l)))
	}
	u, _ := l.Args()
	return u
}

// order returns the well-founded order of the measure type ty, and the
// proof that it is well-founded: < for Nat, the lexicographic order for
// pairs of measures, and the instance of WellFoundedRelation otherwise.
func (e *elab) order(pos syntax.Pos, ty *kernel.Expr) (rel, wf *kernel.Expr) {
	t := e.whnf(pos, ty)
	f, args := kernel.AppArgs(t)
	if f.Kind() == kernel.KConst {
		switch f.ConstName() {
		case kernel.MkName(preludePath, "Nat"):
			return preludeConst("Nat.Lt"), kernel.App(preludeConst("NatLtWf"))
		case kernel.MkName(preludePath, "Prod"):
			rx, wx := e.order(pos, args[0])
			ry, wy := e.order(pos, args[1])
			ls := f.Levels()
			rel := kernel.App(preludeConst("Lex", ls...), args[0], args[1], rx, ry)
			wf := kernel.App(preludeConst("LexWf", ls...), args[0], args[1], rx, ry, wx, wy)
			return rel, wf
		}
	}
	// Other types, through their instance. Nat and pairs, above, are the
	// instances NatWfRel and ProdWfRel unfolded.
	ls, inst, goal := e.resolveNow(pos, "WellFoundedRelation", ty)
	if inst == nil {
		e.fail(pos, "a measure must have a well-founded order: no instance of %s", e.str(goal))
	}
	rel = kernel.App(preludeConst("WellFoundedRelation.rel", ls...), ty, inst)
	wf = kernel.App(preludeConst("WellFoundedRelation.wf", ls...), ty, inst)
	return e.instantiate(rel), e.instantiate(wf)
}

// lt returns the proposition a < b in the order of the measure type ty, as
// the prover states it: for Nat as the elaborator writes a < b.
func (e *elab) lt(pos syntax.Pos, ty, a, b *kernel.Expr) *kernel.Expr {
	f, _ := kernel.AppArgs(e.whnf(pos, ty))
	if f.ConstName() == kernel.MkName(preludePath, "Nat") {
		return e.eq(pos, boolType, kernel.App(preludeConst("Nat.Ble"), kernel.App(preludeConst("Nat.Add"), a, kernel.NatLitU(1)), b), preludeConst("Bool.true"))
	}
	rel, _ := e.order(pos, ty)
	return kernel.App(rel, a, b)
}

// wfMember is a member compiled by well-founded recursion.
type wfMember struct {
	*recMember
	g      *wfGroup
	i      int          // its index in the group
	packed *kernel.Expr // the type of its packed parameters
	pl     *kernel.Expr // a local of that type
	vary   []*kernel.Expr
	nproof int // auxiliary theorems of obligations
}

// wfGroup is a recursive part compiled by well-founded recursion. The
// packed parameters of its members are injected into one type D, a PSum
// for several members.
type wfGroup struct {
	c       *checker
	e       *elab
	ms      []*wfMember
	fixed   int
	D       *kernel.Expr
	rel, wf *kernel.Expr // the order of D, and its proof
	C       *kernel.Expr // the motive of Fix: λ(d). the result
	d       *kernel.Expr // a local of type D
	ihTy    *kernel.Expr // the type of F's ih, at d
}

// compileWF compiles a recursive part of a group by well-founded
// recursion on the measures of its decreasing clauses, and adds it.
func (c *checker) compileWF(ms []*member) bool {
	for _, m := range ms {
		if m.dec == nil {
			c.errorf(m.di.obj.Pos, "%s needs a decreasing clause: it is mutually recursive with %s, which has one (§6.9)", m.di.obj.Name, otherWithDec(ms))
			return false
		}
	}
	if len(ms) > 1 {
		for _, m := range ms[1:] {
			if !m.e.isDefEq(m.dec.Pos(), m.mty, ms[0].mty) {
				c.errorf(m.dec.Pos(), "the measures of mutually recursive declarations must have the same type: %s and %s",
					m.e.str(ms[0].mty), m.e.str(m.mty))
				return false
			}
		}
	}
	var rs []*recMember
	for _, m := range ms {
		bs, res := open(m.ty, len(m.binders))
		body := m.val
		for range bs {
			body = body.Body()
		}
		rs = append(rs, &recMember{member: m, bs: bs, body: kernel.Instantiate(body, bs...), res: res})
	}
	fixed := c.fixedPrefix(rs)
	r := rs[0]
	ok := false
	r.e.protect(func() {
		defer func() {
			if x := recover(); x != nil {
				t, isFail := x.(*termination)
				if !isFail {
					panic(x)
				}
				c.errorf(t.pos, "%s", t.msg)
			}
		}()
		ok = c.wellFounded(rs, fixed)
	})
	return ok
}

func otherWithDec(ms []*member) string {
	for _, m := range ms {
		if m.dec != nil {
			return m.di.obj.Name
		}
	}
	return ""
}

// wellFounded compiles the members rs.
func (c *checker) wellFounded(rs []*recMember, fixed int) bool {
	e := rs[0].e
	pos := rs[0].dec.Pos()
	mrel, mwf := e.order(pos, rs[0].mty)
	g := &wfGroup{c: c, e: e, fixed: fixed}
	for i, r := range rs {
		w := &wfMember{recMember: r, g: g, i: i, vary: r.bs[fixed:]}
		if len(w.vary) == 0 {
			fail(c.firstCall(r), "cannot prove termination of %s: every call passes its parameters unchanged", r.di.obj.Name)
		}
		w.packed = c.packType(e, w.vary)
		w.pl = w.vary[0]
		if len(w.vary) > 1 {
			w.pl = kernel.NewLocal("p", kernel.BDefault, w.packed)
		}
		g.ms = append(g.ms, w)
	}
	v := e.sortOf(rs[0].dec, rs[0].res)
	for _, w := range g.ms[1:] {
		if l := e.sortOf(w.dec, w.res); !kernel.LevelEquiv(e.instLevel(l), e.instLevel(v)) {
			fail(w.di.obj.Pos, "cannot compile %s with %s: their results must be in the same universe, not %s and %s",
				w.di.obj.Name, rs[0].di.obj.Name, e.str(kernel.Sort(v)), e.str(kernel.Sort(l)))
		}
	}
	// D, the measure on it, and the motive C.
	mty := rs[0].mty
	d := kernel.NewLocal("d", kernel.BDefault, g.sumType(0))
	g.D = d.Type()
	mbody := g.sumCases(d, 0, kernel.LamOver([]*kernel.Expr{d}, mty), func(w *wfMember, p *kernel.Expr) *kernel.Expr {
		return headBeta(w.measure, append(slices.Clone(w.bs[:fixed]), c.unpack(p, w.vary)...))
	})
	mf := kernel.LamOver([]*kernel.Expr{d}, mbody)
	du := e.sortOf(rs[0].dec, g.D)
	mu := e.sortOf(rs[0].dec, mty)
	g.rel = kernel.App(preludeConst("InvImage", du, mu), g.D, mty, mrel, mf)
	g.wf = kernel.App(preludeConst("InvImageWf", du, mu), g.D, mty, mrel, mf, mwf)
	if _, ok := c.env.Lookup(kernel.MkName(preludePath, "WfGen")); ok {
		// Lazy accessibility proofs, so that evaluation does not unfold
		// the measure's own, whose cost may grow with the values.
		g.wf = kernel.App(preludeConst("WfGen", du), g.D, g.rel, kernel.NatLitU(64), g.wf)
	}
	cbody := g.sumCases(d, 0, kernel.LamOver([]*kernel.Expr{d}, kernel.Sort(v)), func(w *wfMember, p *kernel.Expr) *kernel.Expr {
		return replace(w.res, w.vary, c.unpack(p, w.vary))
	})
	g.C = kernel.LamOver([]*kernel.Expr{d}, cbody)

	// F = λ(d, ih). the body of the member that d is for, with its
	// parameters taken apart.
	q := kernel.NewLocal("q", kernel.BDefault, g.D)
	hq := kernel.NewLocal("h", kernel.BDefault, kernel.App(g.rel, q, d))
	ih := kernel.NewLocal("ih", kernel.BDefault, kernel.PiOver([]*kernel.Expr{q, hq}, kernel.App(g.C, q)))
	g.d, g.ihTy = d, ih.Type()
	var F *kernel.Expr
	if len(g.ms) == 1 {
		F = g.ms[0].function()
	} else {
		mot := kernel.LamOver([]*kernel.Expr{d}, kernel.PiOver([]*kernel.Expr{ih}, kernel.App(g.C, d)))
		body := kernel.App(g.sumCases(d, 0, mot, func(w *wfMember, p *kernel.Expr) *kernel.Expr {
			return headBeta(w.function(), []*kernel.Expr{p})
		}), ih)
		F = kernel.LamOver([]*kernel.Expr{d, ih}, body)
	}

	ok := true
	for _, w := range g.ms {
		fix := kernel.App(preludeConst("WellFounded.Fix", du, v), g.D, g.rel, g.C, g.wf, F, g.inj(w.i, c.pack(e, w.vary, w.vary)))
		val := kernel.LamOver(w.bs, fix)
		ty := kernel.PiOver(w.bs, w.res)
		p := w.di.obj.Pos
		ok = w.e.protect(func() {
			w.e.closed(p, ty, val)
			if w.thm {
				w.e.add(p, c.env.AddTheorem(w.di.obj.KName, w.lps, ty, val))
			} else {
				w.e.add(p, c.env.AddDefinition(w.di.obj.KName, w.lps, ty, val))
			}
		}) && ok
	}
	return ok
}

// function returns λ(p, ih). body for member w: F at w's injection, with p
// taken apart into the parameters.
func (w *wfMember) function() *kernel.Expr {
	g := w.g
	ih := kernel.NewLocal("ih", kernel.BDefault, replace(g.ihTy, []*kernel.Expr{g.d}, []*kernel.Expr{g.inj(w.i, w.pl)}))
	rw := &rewriter{c: g.c, e: g.e, call: w.call}
	sc := rscope{cur: slices.Clone(w.vary), ctx: slices.Clone(w.bs)}
	inner := func(ih *kernel.Expr) *kernel.Expr {
		sc.tracked = []*kernel.Expr{ih}
		return rw.rewrite(w.body, sc.with(ih))
	}
	var body *kernel.Expr
	if len(w.vary) == 1 {
		body = inner(ih)
	} else {
		C := kernel.LamOver([]*kernel.Expr{w.pl}, kernel.App(g.C, g.inj(w.i, w.pl)))
		body = g.c.unpackCases(g.e, w.pl, w.vary, ih, C, inner)
	}
	return kernel.LamOver([]*kernel.Expr{w.pl, ih}, body)
}

// sumType returns the PSum of the packed types of the members from i on.
func (g *wfGroup) sumType(i int) *kernel.Expr {
	if i == len(g.ms)-1 {
		return g.ms[i].packed
	}
	a, b := g.ms[i].packed, g.sumType(i+1)
	return kernel.App(preludeConst("PSum", g.sortOf(a), g.sortOf(b)), a, b)
}

func (g *wfGroup) sortOf(t *kernel.Expr) *kernel.Level { return g.e.sortOf(&syntax.Name{}, t) }

// inj injects p, packed parameters of member i, into D.
func (g *wfGroup) inj(i int, p *kernel.Expr) *kernel.Expr {
	if len(g.ms) == 1 {
		return p
	}
	var t *kernel.Expr
	if i == len(g.ms)-1 {
		t = p
	} else {
		a, b := g.ms[i].packed, g.sumType(i+1)
		t = kernel.App(preludeConst("PSum.Inl", g.sortOf(a), g.sortOf(b)), a, b, p)
	}
	for k := min(i, len(g.ms)-2); k >= 0; k-- {
		if k == i {
			continue
		}
		a, b := g.ms[k].packed, g.sumType(k+1)
		t = kernel.App(preludeConst("PSum.Inr", g.sortOf(a), g.sortOf(b)), a, b, t)
	}
	return t
}

// sumCases eliminates d, a value of the sum of the packed types of the
// members from i on, into motive: for member w's part p, into f(w, p).
// motive is λ(d). T, for d of the whole sum D, and the members' cases
// are at their injections.
func (g *wfGroup) sumCases(d *kernel.Expr, i int, motive *kernel.Expr, f func(w *wfMember, p *kernel.Expr) *kernel.Expr) *kernel.Expr {
	if len(g.ms) == 1 {
		return f(g.ms[0], d)
	}
	return g.sumCasesAt(d, i, motive, func(t *kernel.Expr) *kernel.Expr { return t }, f)
}

// sumCasesAt is sumCases for d, of the sum from member i on, which wrap
// injects into D.
func (g *wfGroup) sumCasesAt(d *kernel.Expr, i int, motive *kernel.Expr, wrap func(*kernel.Expr) *kernel.Expr, f func(w *wfMember, p *kernel.Expr) *kernel.Expr) *kernel.Expr {
	if i == len(g.ms)-1 {
		return f(g.ms[i], d)
	}
	e := g.e
	a, b := g.ms[i].packed, g.sumType(i+1)
	ls := []*kernel.Level{g.sortOf(a), g.sortOf(b)}
	y := kernel.NewLocal("d", kernel.BDefault, d.Type())
	mbody := headBeta(motive, []*kernel.Expr{wrap(y)})
	level := e.sortLevel(&syntax.Name{}, mbody, e.inferType(syntax.NoPos, mbody))
	cm := kernel.LamOver([]*kernel.Expr{y}, mbody)
	pa := kernel.NewLocal("p", kernel.BDefault, a)
	inl := f(g.ms[i], pa)
	pb := kernel.NewLocal("rest", kernel.BDefault, b)
	inrWrap := func(t *kernel.Expr) *kernel.Expr {
		return wrap(kernel.App(preludeConst("PSum.Inr", ls...), a, b, t))
	}
	inr := g.sumCasesAt(pb, i+1, motive, inrWrap, f)
	return kernel.App(preludeConst("PSum.CasesOn", append([]*kernel.Level{level}, ls...)...), a, b, cm, d,
		kernel.LamOver([]*kernel.Expr{pa}, inl), kernel.LamOver([]*kernel.Expr{pb}, inr))
}

// packType returns the type of the values xs packed: nested PSigmas.
func (c *checker) packType(e *elab, xs []*kernel.Expr) *kernel.Expr {
	if len(xs) == 1 {
		return xs[0].Type()
	}
	rest := c.packType(e, xs[1:])
	a := xs[0].Type()
	u, v := e.sortOf(&syntax.Name{}, a), e.sortOf(&syntax.Name{}, rest)
	return kernel.App(preludeConst("PSigma", u, v), a, kernel.LamOver(xs[:1], rest))
}

// pack returns the values vs of the locals xs packed.
func (c *checker) pack(e *elab, xs, vs []*kernel.Expr) *kernel.Expr {
	if len(xs) == 1 {
		return vs[0]
	}
	// The later values may depend on the earlier ones.
	ys := make([]*kernel.Expr, len(xs)-1)
	for i, x := range xs[1:] {
		ys[i] = kernel.NewLocal(x.Name(), x.Info(), replace(x.Type(), xs[:1+i], append(slices.Clone(vs[:1]), ys[:i]...)))
	}
	rest := c.pack(e, ys, vs[1:])
	a := xs[0].Type()
	u, v := e.sortOf(&syntax.Name{}, a), e.sortOf(&syntax.Name{}, c.packType(e, xs[1:]))
	fam := kernel.LamOver(xs[:1], c.packType(e, xs[1:]))
	return kernel.App(preludeConst("PSigma.Mk", u, v), a, fam, vs[0], rest)
}

// unpack returns the components of p, packed from locals like xs, as
// projections.
func (c *checker) unpack(p *kernel.Expr, xs []*kernel.Expr) []*kernel.Expr {
	if len(xs) == 1 {
		return []*kernel.Expr{p}
	}
	name := kernel.MkName(preludePath, "PSigma")
	first := kernel.Proj(name, 0, p)
	rest := c.unpack(kernel.Proj(name, 1, p), xs[1:])
	return append([]*kernel.Expr{first}, rest...)
}

// unpackCases takes p apart, a value packed from locals like xs, with
// PSigma.CasesOn, into xs themselves, and builds body(ih) there. ih,
// whose type mentions p, is generalized at each step. C is the motive of
// Fix at p's level: λ(p). result.
func (c *checker) unpackCases(e *elab, p *kernel.Expr, xs []*kernel.Expr, ih, C *kernel.Expr, body func(ih *kernel.Expr) *kernel.Expr) *kernel.Expr {
	f, args := kernel.AppArgs(e.whnf(syntax.NoPos, p.Type()))
	ls := f.Levels()
	y := kernel.NewLocal("p", kernel.BDefault, p.Type())
	ihY := kernel.NewLocal(ih.Name(), kernel.BDefault, replace(ih.Type(), []*kernel.Expr{p}, []*kernel.Expr{y}))
	mbody := kernel.PiOver([]*kernel.Expr{ihY}, kernel.App(C, y))
	level := e.sortLevel(&syntax.Name{}, mbody, e.inferType(syntax.NoPos, mbody))
	x1 := xs[0]
	rest := xs[1]
	if len(xs) > 2 {
		rest = kernel.NewLocal("rest", kernel.BDefault, kernel.App(args[1], x1))
	}
	mk := kernel.App(preludeConst("PSigma.Mk", ls...), args[0], args[1], x1, rest)
	ih2 := kernel.NewLocal(ih.Name(), kernel.BDefault, replace(ih.Type(), []*kernel.Expr{p}, []*kernel.Expr{mk}))
	var inner *kernel.Expr
	if len(xs) == 2 {
		inner = body(ih2)
	} else {
		r := kernel.NewLocal("rest", kernel.BDefault, rest.Type())
		inner = c.unpackCases(e, rest, xs[1:], ih2, kernel.LamOver([]*kernel.Expr{r}, kernel.App(C, replace(mk, []*kernel.Expr{rest}, []*kernel.Expr{r}))), body)
	}
	minor := kernel.LamOver([]*kernel.Expr{x1, rest, ih2}, inner)
	t := kernel.App(preludeConst("PSigma.CasesOn", append([]*kernel.Level{level}, ls...)...), args[0], args[1], kernel.LamOver([]*kernel.Expr{y}, mbody), p, minor)
	return kernel.App(t, ih)
}

// call replaces a recursive call, in the body of member w, by
// ih(args, proof).
func (w *wfMember) call(rw *rewriter, o recOcc, args []*kernel.Expr, sc rscope) *kernel.Expr {
	e, g := w.e, w.g
	var t *wfMember
	for _, m := range g.ms {
		if m.di.obj == o.obj {
			t = m
		}
	}
	if t == nil || len(args) < len(t.bs) {
		fail(o.pos, "cannot prove termination of %s: this call does not give all its arguments", o.obj.Name)
	}
	for k := range g.fixed {
		if args[k] != w.bs[k] {
			fail(o.pos, "cannot prove termination of %s: this call changes %s", o.obj.Name, t.bs[k].Name())
		}
	}
	var vals []*kernel.Expr
	for _, a := range args[g.fixed:len(t.bs)] {
		vals = append(vals, rw.rewrite(a, sc))
	}
	ih := sc.tracked[len(sc.tracked)-1]
	fixedArgs := slices.Clone(w.bs[:g.fixed])
	m1 := headBeta(t.measure, append(slices.Clone(fixedArgs), vals...))
	m0 := headBeta(w.measure, append(slices.Clone(fixedArgs), sc.cur...))
	goal := e.lt(o.pos, w.mty, m1, m0)
	proof := w.abstractProof(goal, w.obligation(o, goal, sc), sc)
	out := kernel.App(ih, g.inj(t.i, g.c.pack(e, t.vary, vals)), proof)
	for _, a := range args[len(t.bs):] {
		out = kernel.App(out, rw.rewrite(a, sc))
	}
	return out
}

func (w *wfMember) c() *checker { return w.e.c }

// obligation proves goal, that the measure decreases at a call: by the
// proof of the decreasing clause, or by the default prover.
func (w *wfMember) obligation(o recOcc, goal *kernel.Expr, sc rscope) *kernel.Expr {
	e := w.e
	if w.dec.Proof != nil {
		// The proof is elaborated at the call, with its locals in scope.
		// Its own errors are dropped for one at the call.
		var p *kernel.Expr
		n, failed, scope := e.c.diags.Len(), e.failed, len(e.scope)
		for _, l := range sc.ctx {
			e.push(l.Name(), l)
		}
		ok := e.protect(func() {
			p = e.finish(e.proof(w.dec.Proof, goal))[0]
		})
		e.scope = e.scope[:scope]
		if !ok || e.failed && !failed {
			e.c.diags.Truncate(n)
			e.failed = failed
			fail(o.pos, "cannot prove termination of %s: the proof of the decreasing clause fails here, for %s", o.obj.Name, e.str(goal))
		}
		return p
	}
	if p := w.prove(o.pos, w.mty, goal, sc); p != nil {
		return p
	}
	if p := w.proveArith(o.pos, goal, sc); p != nil {
		return p
	}
	// The hypotheses, the latest local of each name.
	var hyps []string
	seen := map[string]bool{}
	for i := len(sc.ctx) - 1; i >= 0; i-- {
		h := sc.ctx[i]
		if seen[h.Name()] {
			continue
		}
		seen[h.Name()] = true
		if e.isProp(&syntax.Name{}, h.Type()) && h != sc.tracked[len(sc.tracked)-1] {
			hyps = append([]string{fmt.Sprintf("%s : %s", h.Name(), e.str(h.Type()))}, hyps...)
		}
	}
	msg := fmt.Sprintf("cannot prove termination of %s: the measure must decrease at this call, but %s is not proved", o.obj.Name, e.str(goal))
	if len(hyps) > 0 {
		msg += " from " + strings.Join(hyps, ", ")
	}
	fail(o.pos, "%s", msg)
	return nil
}

// prove is the first part of the default prover of decreasing
// obligations, a < b in the order of the measure type ty: a hypothesis, a
// closed goal that computes, n < n + 1 and a < b → a < b + 1 for Nat,
// and the constructors of Lex for tuples. proveArith comes after.
func (w *wfMember) prove(pos syntax.Pos, ty, goal *kernel.Expr, sc rscope) *kernel.Expr {
	e := w.e
	for i := len(sc.ctx) - 1; i >= 0; i-- {
		if h := sc.ctx[i]; e.isDefEq(pos, h.Type(), goal) {
			return h
		}
	}
	t := e.whnf(pos, ty)
	f, targs := kernel.AppArgs(t)
	switch f.ConstName() {
	case kernel.MkName(preludePath, "Nat"):
		refl := kernel.App(preludeConst("Eq.Refl", kernel.LNum(1)), boolType, preludeConst("Bool.true"))
		if e.isDefEq(pos, e.inferType(pos, refl), goal) {
			return refl
		}
		_, args := kernel.AppArgs(goal)
		// goal is Ble(a + 1, b) == true.
		_, bargs := kernel.AppArgs(args[1])
		_, aargs := kernel.AppArgs(bargs[0])
		a, b := aargs[0], bargs[1]
		m := &matcher{e: e, sw: &syntax.Switch{}}
		c, cargs, ok := m.ctorView(pos, b)
		if !ok || c != kernel.MkName(preludePath, "Nat", "Succ") {
			return nil
		}
		b1 := cargs[0]
		if e.isDefEq(pos, a, b1) {
			return kernel.App(preludeConst("Nat.LtSuccSelf"), a)
		}
		if p := w.prove(pos, ty, e.lt(pos, ty, a, b1), sc); p != nil {
			return kernel.App(preludeConst("Nat.LtSucc"), a, b1, p)
		}
	case kernel.MkName(preludePath, "Prod"):
		_, args := kernel.AppArgs(goal)
		pa, pb := e.whnf(pos, args[len(args)-2]), e.whnf(pos, args[len(args)-1])
		_, as := kernel.AppArgs(pa)
		_, bs := kernel.AppArgs(pb)
		if len(as) != 4 || len(bs) != 4 {
			return nil
		}
		a1, a2, b1, b2 := as[2], as[3], bs[2], bs[3]
		rx, _ := e.order(pos, targs[0])
		ry, _ := e.order(pos, targs[1])
		params := []*kernel.Expr{targs[0], targs[1], rx, ry}
		if e.isDefEq(pos, a1, b1) {
			if p := w.prove(pos, targs[1], e.lt(pos, targs[1], a2, b2), sc); p != nil {
				return kernel.App(preludeConst("Lex.Right", f.Levels()...), append(params, a1, a2, b2, p)...)
			}
			return nil
		}
		if p := w.prove(pos, targs[0], e.lt(pos, targs[0], a1, b1), sc); p != nil {
			return kernel.App(preludeConst("Lex.Left", f.Levels()...), append(params, a1, b1, a2, b2, p)...)
		}
	}
	return nil
}

// abstractProof states a large proof of an obligation as an auxiliary
// theorem f._decreasingN, over the locals it mentions, and returns that
// applied to them. Evaluation then copies a constant, not the proof, at
// each step, as Lean abstracts nested proofs.
func (w *wfMember) abstractProof(goal, p *kernel.Expr, sc rscope) *kernel.Expr {
	e := w.e
	p, goal = e.instantiate(p), e.instantiate(goal)
	if termSize(p) < 64 || e.hasMeta(p) || e.hasMeta(goal) {
		return p
	}
	order := append(slices.Clone(w.bs), sc.ctx...)
	need := map[uint64]bool{}
	mark := func(t *kernel.Expr) {
		forEachExpr(t, func(x *kernel.Expr) bool {
			if x.Kind() == kernel.KFVar {
				need[x.ID()] = true
			}
			return x.HasFVar()
		})
	}
	mark(goal)
	mark(p)
	for i := len(order) - 1; i >= 0; i-- {
		if need[order[i].ID()] {
			mark(order[i].Type())
		}
	}
	var xs []*kernel.Expr
	found := map[uint64]bool{}
	for _, x := range order {
		if need[x.ID()] && !found[x.ID()] {
			if x.Value() != nil {
				return p
			}
			xs = append(xs, x)
			found[x.ID()] = true
		}
	}
	if len(found) != len(need) {
		return p
	}
	w.nproof++
	name := w.di.obj.KName.Append(fmt.Sprintf("_decreasing%d", w.nproof))
	if err := e.c.env.AddTheorem(name, w.lps, kernel.PiOver(xs, goal), kernel.LamOver(xs, p)); err != nil {
		return p
	}
	var ls []*kernel.Level
	for _, l := range w.lps {
		ls = append(ls, kernel.LParam(l))
	}
	return kernel.App(kernel.Const(name, ls...), xs...)
}

// proveArith proves an obligation by omega, from the hypotheses in scope
// and, for each x % y in it with y not a literal, x % y < y by ModLt, if
// omega proves y > 0 (§6.9).
func (w *wfMember) proveArith(pos syntax.Pos, goal *kernel.Expr, sc rscope) *kernel.Expr {
	e := w.e
	locals := append(slices.Clone(w.bs), sc.ctx...)
	var extra [][2]*kernel.Expr
	forEachExpr(e.instantiate(goal), func(x *kernel.Expr) bool {
		f, args := kernel.AppArgs(x)
		if isPrelude(f, "Nat.Mod") && len(args) == 2 && intValue(args[1]) == nil && !x.HasLooseBVars() {
			y := args[1]
			pos0 := e.omegaProve(pos, e.lt(pos, natType, kernel.NatLitU(0), y), locals, nil)
			if pos0 != nil {
				p := kernel.App(preludeConst("Nat.ModLt"), args[0], y, pos0)
				extra = append(extra, [2]*kernel.Expr{e.lt(pos, natType, x, y), p})
			}
		}
		return true
	})
	return e.omegaProve(pos, goal, locals, extra)
}
