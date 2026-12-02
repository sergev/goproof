package elab

import (
	"goproof/kernel"
	"goproof/syntax"
)

// simp (§7.8) rewrites the target bottom-up to a fixed point. Terms are
// rewritten with == proofs, combined by CongrArg; propositions with <->
// proofs, combined by the congruence lemmas of the connectives, so that
// no axiom is needed. It does not rewrite under binders.

// maxSimpSteps bounds the rewrites of one simp.
const maxSimpSteps = 5000

// simpRule is a rule: a constant, instantiated afresh at each use, or a
// term, such as a hypothesis.
type simpRule struct {
	name  kernel.Name  // a constant, or
	term  *kernel.Expr // a term
	isDef *Object      // or a definition to unfold
}

// simpRun is the state of one simp.
type simpRun struct {
	e     *elab
	st    *proofState
	pos   syntax.Pos
	rules map[string][]simpRule
	steps int
	memo  map[*kernel.Expr]simpResult
}

type simpResult struct{ to, proof *kernel.Expr }

// ruleKey returns the key of the head of t: a constant's name or a
// local's identity, or "" for other heads.
func ruleKey(t *kernel.Expr) string {
	f, _ := kernel.AppArgs(t)
	switch f.Kind() {
	case kernel.KConst:
		return f.ConstName().String()
	case kernel.KFVar:
		return "fvar " + f.Name() + itoa(int(f.ID()))
	case kernel.KPi:
		return "->"
	}
	return ""
}

// instRule returns a fresh instance of a rule: its proof and statement,
// with its parameters as metavariables.
func (s *simpRun) instRule(r simpRule) (proof, ty *kernel.Expr) {
	e := s.e
	if r.term != nil {
		proof, ty = r.term, e.instantiate(e.inferType(s.pos, r.term))
	} else {
		d, _ := e.c.env.Lookup(r.name)
		var ls []*kernel.Level
		for _, p := range d.LevelParams() {
			ls = append(ls, e.newLevelMeta(s.pos, p, "a level of "+r.name.String()))
		}
		proof = kernel.Const(r.name, ls...)
		ty = kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), ls)
	}
	for {
		w := ty
		if w.Kind() != kernel.KPi {
			w = e.whnf(s.pos, ty)
			if w.Kind() != kernel.KPi || isRuleShape(ty) {
				return proof, ty
			}
		}
		m := e.newMeta(w.Type(), s.pos, w.Name(), "a parameter of a simp rule")
		proof, ty = kernel.App(proof, m), kernel.Instantiate(w.Body(), m)
	}
}

// isRuleShape reports whether ty is a statement as it is, not to open:
// an implication between propositions is a rule p -> q, not a
// conditional one, only once T4 discharges hypotheses.
func isRuleShape(ty *kernel.Expr) bool {
	f, _ := kernel.AppArgs(ty)
	return isPrelude(f, "Eq") || isPrelude(f, "Iff") || isPrelude(f, "Not")
}

// add adds a rule under the key of its left side.
func (s *simpRun) add(r simpRule) {
	var lhs *kernel.Expr
	if r.isDef != nil {
		lhs = kernel.Const(r.isDef.KName)
	} else {
		mk := s.e.mark()
		_, ty := s.instRule(r)
		lhs = s.e.instantiate(simpLHSOpen(ty))
		s.e.undo(mk)
	}
	k := ruleKey(lhs)
	if k == "" {
		return
	}
	s.rules[k] = append(s.rules[k], r)
}

// simpLHSOpen is simpLHS of a statement whose parameters are open.
func simpLHSOpen(ty *kernel.Expr) *kernel.Expr {
	f, args := kernel.AppArgs(ty)
	switch {
	case isPrelude(f, "Eq") && len(args) == 3:
		return args[1]
	case isPrelude(f, "Iff") && len(args) == 2:
		return args[0]
	case isPrelude(f, "Not") && len(args) == 1:
		return args[0]
	}
	return ty
}

func (s *simpRun) step() {
	s.steps++
	if s.steps > maxSimpSteps {
		s.e.tfail(s.st, s.pos, "simp: more than %d rewrites: a rule may loop", maxSimpSteps)
	}
}

// The proofs are built with explicit arguments: inferring them from
// the proofs would take time quadratic in the length of a chain.

// eqTrans chains p : a == b and q : b == c at type A in Sort(l), either
// nil for Eq.Refl.
func eqTrans(A *kernel.Expr, l *kernel.Level, a, b, c, p, q *kernel.Expr) *kernel.Expr {
	switch {
	case p == nil:
		return q
	case q == nil:
		return p
	}
	return kernel.App(preludeConst("Eq.Trans", l), A, a, b, c, p, q)
}

// iffTrans chains p : a <-> b and q : b <-> c, either nil for IffRefl.
func iffTrans(a, b, c, p, q *kernel.Expr) *kernel.Expr {
	switch {
	case p == nil:
		return q
	case q == nil:
		return p
	}
	return kernel.App(preludeConst("Iff.Trans"), a, b, c, p, q)
}

// term rewrites the term t: it returns u and a proof of t == u, or nil
// if t is unchanged.
func (s *simpRun) term(t *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	t = e.instantiate(t)
	if r, ok := s.memo[t]; ok {
		return r.to, r.proof
	}
	A := e.inferType(s.pos, t)
	l := e.sortOfType(s.pos, A)
	cur, proof := s.congr(t)
	for {
		u, p := s.rewriteTop(cur, false)
		if p == nil {
			break
		}
		proof = eqTrans(A, l, t, cur, u, proof, p)
		v, q := s.congr(u)
		proof = eqTrans(A, l, t, u, v, proof, q)
		cur = v
	}
	s.memo[t] = simpResult{cur, proof}
	return cur, proof
}

// congr rewrites the arguments of the application t that it may: those
// whose binders are not instance-implicit or dependent, and that are not
// types or proofs.
func (s *simpRun) congr(t *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	f, args := kernel.AppArgs(t)
	if len(args) == 0 || t.HasLooseBVars() || f.Kind() == kernel.KLam {
		return t, nil
	}
	fty := e.inferType(s.pos, f)
	resTy := e.inferType(s.pos, t)
	lr := e.sortOfType(s.pos, resTy)
	cur := append([]*kernel.Expr{}, args...)
	prev := t
	var proof *kernel.Expr
	for i, a := range args {
		pi := e.whnf(s.pos, fty)
		if pi.Kind() != kernel.KPi {
			break
		}
		fty = kernel.Instantiate(pi.Body(), a)
		if pi.Info() == kernel.BInstImplicit || pi.Body().HasLooseBVars() {
			continue
		}
		aty := e.inferType(s.pos, a)
		if w := e.whnf(s.pos, aty); w.Kind() == kernel.KSort || e.isProp(&syntax.Name{}, aty) {
			continue
		}
		a2, p := s.term(a)
		if p == nil {
			continue
		}
		x := kernel.NewLocal("x", kernel.BDefault, aty)
		ctx := append(append(append([]*kernel.Expr{}, cur[:i]...), x), cur[i+1:]...)
		motive := kernel.LamOver([]*kernel.Expr{x}, kernel.App(f, ctx...))
		cur[i] = a2
		next := kernel.App(f, cur...)
		step := kernel.App(preludeConst("CongrArg", e.sortOfType(s.pos, aty), lr), aty, resTy, a, a2, motive, p)
		proof = eqTrans(resTy, lr, t, prev, next, proof, step)
		prev = next
	}
	if proof == nil {
		return t, nil
	}
	return prev, proof
}

// rewriteTop rewrites t at its head by one rule: with an equation, or, if
// prop, also with an equivalence. It returns the result and its proof,
// of t == u, or of t <-> u for an equivalence, or nil.
func (s *simpRun) rewriteTop(t *kernel.Expr, prop bool) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	for _, r := range s.rules[ruleKey(t)] {
		if r.isDef != nil {
			u := e.unfoldHead(t)
			if u == nil || kernel.Equal(u, t) {
				continue
			}
			s.step()
			A := e.inferType(s.pos, t)
			proof := kernel.App(preludeConst("Eq.Refl", e.sortOfType(s.pos, A)), A, t)
			if prop {
				proof = kernel.App(preludeConst("IffOfEq"), t, u, proof)
			}
			return u, proof
		}
		mk := e.mark()
		proof, ty := s.instRule(r)
		f, args := kernel.AppArgs(ty)
		var lhs, rhs *kernel.Expr
		kind := "Prop"
		switch {
		case isPrelude(f, "Eq") && len(args) == 3:
			lhs, rhs, kind = args[1], args[2], "Eq"
		case isPrelude(f, "Iff") && len(args) == 2:
			lhs, rhs, kind = args[0], args[1], "Iff"
		case isPrelude(f, "Not") && len(args) == 1:
			lhs, rhs, kind = args[0], preludeConst("False"), "Not"
		default:
			lhs, rhs = ty, preludeConst("True")
		}
		if kind != "Eq" && !prop || !e.matchKeyed(s.pos, lhs, t) {
			e.undo(mk)
			continue
		}
		proof, rhs = e.instantiate(proof), e.instantiate(rhs)
		if e.hasMeta(proof) || kernel.Equal(rhs, t) {
			e.undo(mk)
			continue
		}
		s.step()
		switch kind {
		case "Eq":
			if prop {
				proof = kernel.App(preludeConst("IffOfEq"), t, rhs, proof)
			}
		case "Not":
			proof = kernel.App(preludeConst("IffFalseIntro"), t, proof)
		case "Prop":
			proof = kernel.App(preludeConst("IffTrueIntro"), t, proof)
		}
		return rhs, proof
	}
	return t, nil
}

// prop rewrites the proposition p: it returns q and a proof of p <-> q,
// or nil if p is unchanged.
func (s *simpRun) prop(p *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	p = s.e.instantiate(p)
	cur, proof := s.propCongr(p)
	for {
		u, h := s.rewriteTop(cur, true)
		if h == nil {
			break
		}
		proof = iffTrans(p, cur, u, proof, h)
		v, q := s.propCongr(u)
		proof = iffTrans(p, u, v, proof, q)
		cur = v
	}
	return cur, proof
}

// propCongr rewrites inside the proposition p: under its connectives, or
// in the arguments of an atom.
func (s *simpRun) propCongr(p *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	refl := func(a, h *kernel.Expr) *kernel.Expr {
		if h == nil {
			return kernel.App(preludeConst("IffRefl"), a)
		}
		return h
	}
	f, args := kernel.AppArgs(p)
	two := func(a, b *kernel.Expr, mk func(a, b *kernel.Expr) *kernel.Expr, lemma string) (*kernel.Expr, *kernel.Expr) {
		a2, ha := s.prop(a)
		b2, hb := s.prop(b)
		if ha == nil && hb == nil {
			return p, nil
		}
		return mk(a2, b2), kernel.App(preludeConst(lemma), a, b, a2, b2, refl(a, ha), refl(b, hb))
	}
	app2 := func(a, b *kernel.Expr) *kernel.Expr { return kernel.App(f, a, b) }
	switch {
	case isPrelude(f, "And") && len(args) == 2:
		return two(args[0], args[1], app2, "AndCongr")
	case isPrelude(f, "Or") && len(args) == 2:
		return two(args[0], args[1], app2, "OrCongr")
	case isPrelude(f, "Iff") && len(args) == 2:
		return two(args[0], args[1], app2, "IffCongr")
	case isPrelude(f, "Not") && len(args) == 1:
		a2, ha := s.prop(args[0])
		if ha == nil {
			return p, nil
		}
		return kernel.App(f, a2), kernel.App(preludeConst("NotCongr"), args[0], a2, ha)
	case p.Kind() == kernel.KPi && !p.Body().HasLooseBVars() && e.isProp(&syntax.Name{}, p.Type()):
		return two(p.Type(), p.Body(), func(a, b *kernel.Expr) *kernel.Expr { return kernel.Pi(p.Name(), p.Info(), a, b) }, "ImpCongr")
	}
	q, h := s.term(p)
	if h == nil {
		return p, nil
	}
	return q, kernel.App(preludeConst("IffOfEq"), p, q, h)
}

// simpTactic runs simp on the target.
func (e *elab) simpTactic(st *proofState, t *syntax.Simp) {
	if len(t.At) > 0 {
		e.tfail(st, t.Pos(), "simp at is not supported yet")
	}
	g := st.goals[0]
	s := &simpRun{e: e, st: st, pos: t.Pos(), rules: map[string][]simpRule{}, memo: map[*kernel.Expr]simpResult{}}
	var q, h *kernel.Expr
	e.inGoal(g, func() {
		s.collect(t)
		q, h = s.prop(e.target(g))
	})
	if h == nil {
		e.tfail(st, t.Pos(), "simp made no progress")
	}
	mpr := func(x *kernel.Expr) *kernel.Expr {
		return kernel.App(kernel.Proj(kernel.MkName(preludePath, "Iff"), 1, h), x)
	}
	if isPrelude(q, "True") {
		e.close(st, mpr(preludeConst("True.Intro")))
		return
	}
	// A trivial equation: a == a.
	if f, args := kernel.AppArgs(q); isPrelude(f, "Eq") && len(args) == 3 && e.isDefEq(t.Pos(), args[1], args[2]) {
		e.close(st, mpr(kernel.App(preludeConst("Eq.Refl", f.Levels()...), args[0], args[1])))
		return
	}
	ng := e.newGoal(q, g.scope, t.Pos())
	e.assign(e.goalMeta(g), mpr(ng.mv))
	st.goals[0] = ng
}

// collect gathers the rules of simp: the default set unless only, and
// the listed definitions, lemmas, and hypotheses.
func (s *simpRun) collect(t *syntax.Simp) {
	e := s.e
	if !t.Only {
		for _, n := range e.c.simpSet() {
			s.add(simpRule{name: n})
		}
	}
	for _, x := range t.Lemmas {
		if obj := e.simpObject(x); obj != nil {
			switch obj.Kind {
			case ObjFunc:
				eqs := e.unfoldEquations(obj)
				for _, eq := range eqs {
					s.add(simpRule{name: eq.KName})
				}
				if len(eqs) == 0 {
					s.add(simpRule{isDef: obj})
				}
				continue
			case ObjTheorem, ObjAxiom:
				s.add(simpRule{name: obj.KName})
				continue
			}
		}
		h, _ := e.elab(x, nil)
		s.add(simpRule{term: e.instantiate(h)})
	}
}

// simpObject returns the declaration that a listed name denotes, unless
// it is a local.
func (e *elab) simpObject(x syntax.Expr) *Object {
	switch x := x.(type) {
	case *syntax.Name:
		if e.local(x.Name) != nil {
			return nil
		}
		return e.c.lookup(x.Name)
	case *syntax.Select:
		if t := e.simpObject(x.X); t != nil {
			return e.c.method(t, x.Sel.Name)
		}
	}
	return nil
}

// unfoldHead unfolds the constant at the head of t, or returns nil.
func (e *elab) unfoldHead(t *kernel.Expr) *kernel.Expr {
	f, args := kernel.AppArgs(t)
	if f.Kind() != kernel.KConst {
		return nil
	}
	d, ok := e.c.env.Lookup(f.ConstName())
	if !ok || d.Value() == nil {
		return nil
	}
	return headBeta(kernel.InstantiateLevelParams(d.Value(), d.LevelParams(), f.Levels()), args)
}
