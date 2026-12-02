package elab

import (
	"fmt"
	"slices"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// simp (§7.8) rewrites the target bottom-up to a fixed point. Terms are
// rewritten with == proofs, combined by CongrArg; propositions with <->
// proofs, combined by the congruence lemmas of the connectives, so that
// no axiom is needed. Under forall and exists, the bound variable is a
// local while the body is rewritten (ForallCongr, ExistsCongr), and so
// is the antecedent of an implication (ImpCongrCtx); under a function
// literal, terms are rewritten through Funext, which needs Quot.Sound.

// maxSimpSteps bounds the rewrites of one simp.
const maxSimpSteps = 5000

// simpRule is a rule: a constant, instantiated afresh at each use, or a
// term, such as a hypothesis.
type simpRule struct {
	name  kernel.Name  // a constant, or
	term  *kernel.Expr // a term
	isDef *Object      // or a definition to unfold
	label string       // for simp?: how the call names it, if not by name
	hyp   bool         // for simp?: a hypothesis
}

// simpUsage collects the rules that rewrote something, for simp?.
type simpUsage struct {
	decls, hyps []string
	seen        map[string]bool
}

// simpRun is the state of one simp.
type simpRun struct {
	e     *elab
	st    *proofState
	pos   syntax.Pos
	rules map[string][]simpRule
	steps int
	depth int // of discharging the hypotheses of conditional rules
	memo  map[*kernel.Expr]simpResult
	log   []simpStep // with -v: the rewrites made
	used  *simpUsage // for simp?, or nil
}

// use records that the rule r rewrote something, for simp?.
func (s *simpRun) use(r simpRule) {
	u := s.used
	if u == nil {
		return
	}
	label := r.label
	if label == "" {
		label = s.e.str(kernel.Const(r.name))
	}
	if u.seen[label] {
		return
	}
	u.seen[label] = true
	if r.hyp {
		u.hyps = append(u.hyps, label)
	} else {
		u.decls = append(u.decls, label)
	}
}

// simpStep is a rewrite of simp, for -v.
type simpStep struct {
	rule     string
	from, to *kernel.Expr
}

// maxSimpDepth bounds the nesting of discharges of hypotheses.
const maxSimpDepth = 2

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
func (s *simpRun) instRule(r simpRule) (proof, ty *kernel.Expr, params []*kernel.Expr) {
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
				return proof, ty, params
			}
		}
		m := e.newMeta(w.Type(), s.pos, w.Name(), "a parameter of a simp rule")
		params = append(params, m)
		proof, ty = kernel.App(proof, m), kernel.Instantiate(w.Body(), m)
	}
}

// isRuleShape reports whether ty is the statement of a rule, which is not
// opened further.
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
		_, ty, _ := s.instRule(r)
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

// step counts a rewrite of from to to by rule, and records it with -v.
func (s *simpRun) step(rule string, from, to *kernel.Expr) {
	s.steps++
	if s.e.c.conf.Verbose {
		s.log = append(s.log, simpStep{rule, from, to})
	}
	if s.steps > maxSimpSteps {
		s.e.tfailNotes(s.st, s.pos, s.notes(), "simp: more than %d rewrites: a rule may loop", maxSimpSteps)
	}
}

// notes shows the rewrites made, the first and the last ones.
func (s *simpRun) notes() []string {
	var out []string
	show := func(st simpStep) {
		out = append(out, fmt.Sprintf("%s: %s ~> %s", st.rule, s.e.str(s.e.instantiate(st.from)), s.e.str(s.e.instantiate(st.to))))
	}
	const half = 10
	if len(s.log) <= 2*half {
		for _, st := range s.log {
			show(st)
		}
		return out
	}
	for _, st := range s.log[:half] {
		show(st)
	}
	out = append(out, fmt.Sprintf("… %d more rewrites …", len(s.log)-2*half))
	for _, st := range s.log[len(s.log)-half:] {
		show(st)
	}
	return out
}

// ruleName names a rule, for -v.
func (s *simpRun) ruleName(r simpRule) string {
	switch {
	case r.isDef != nil:
		return "unfold " + r.isDef.Name
	case r.term != nil:
		return s.e.str(r.term)
	}
	return r.name.Last()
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
	if t.Kind() == kernel.KLam {
		u, p := s.lambda(t)
		s.memo[t] = simpResult{u, p}
		return u, p
	}
	A := e.inferType(s.pos, t)
	l := e.sortOfType(s.pos, A)
	cur, proof := s.congr(t, false)
	if u, p := s.cases(cur, A, l); p != nil {
		proof, cur = eqTrans(A, l, t, cur, u, proof, p), u
	}
	if u, p := s.ground(cur, A); p != nil {
		proof, cur = eqTrans(A, l, t, cur, u, proof, p), u
	}
	for {
		s.e.c.poll()
		u, p := s.rewriteTop(cur, false)
		if p == nil {
			u, p = s.linear(cur, A)
		}
		if p == nil {
			// Last, function literals among the arguments, which need
			// Funext: a rule at the head, as DitePos, may make it moot.
			if u, p = s.congr(cur, true); p == nil {
				break
			}
			proof, cur = eqTrans(A, l, t, cur, u, proof, p), u
			continue
		}
		proof = eqTrans(A, l, t, cur, u, proof, p)
		v, q := s.congr(u, false)
		proof = eqTrans(A, l, t, u, v, proof, q)
		cur = v
	}
	s.memo[t] = simpResult{cur, proof}
	return cur, proof
}

// congr rewrites the arguments of the application t that it may: those
// whose binders are not instance-implicit or dependent, and that are not
// types or proofs; function literals only if lambdas.
func (s *simpRun) congr(t *kernel.Expr, lambdas bool) (*kernel.Expr, *kernel.Expr) {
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
		if w := e.whnf(s.pos, aty); w.Kind() == kernel.KSort || e.isProp(&syntax.Name{}, aty) || a.Kind() == kernel.KLam && !lambdas {
			continue
		}
		a2, p := s.term(a)
		if p == nil {
			continue
		}
		next, step := s.congrArg(f, cur, i, a2, p, aty, resTy, lr)
		proof = eqTrans(resTy, lr, t, prev, next, proof, step)
		prev = next
	}
	if proof == nil {
		return t, nil
	}
	return prev, proof
}

// congrArg replaces cur[i], of type aty, by a2, given p: cur[i] == a2. It
// returns f(cur...) after the change, and a proof of the equation.
func (s *simpRun) congrArg(f *kernel.Expr, cur []*kernel.Expr, i int, a2, p, aty, resTy *kernel.Expr, lr *kernel.Level) (*kernel.Expr, *kernel.Expr) {
	a := cur[i]
	x := kernel.NewLocal("x", kernel.BDefault, aty)
	ctx := append(append(append([]*kernel.Expr{}, cur[:i]...), x), cur[i+1:]...)
	motive := kernel.LamOver([]*kernel.Expr{x}, kernel.App(f, ctx...))
	cur[i] = a2
	step := kernel.App(preludeConst("CongrArg", s.e.sortOfType(s.pos, aty), lr), aty, resTy, a, a2, motive, p)
	return kernel.App(f, cur...), step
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
			s.step(s.ruleName(r), t, u)
			s.use(r)
			A := e.inferType(s.pos, t)
			proof := kernel.App(preludeConst("Eq.Refl", e.sortOfType(s.pos, A)), A, t)
			if prop {
				proof = kernel.App(preludeConst("IffOfEq"), t, u, proof)
			}
			return u, proof
		}
		mk := e.mark()
		proof, ty, params := s.instRule(r)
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
		if !s.discharge(params) {
			e.undo(mk)
			continue
		}
		perm := kind == "Eq" && s.permutation(lhs, rhs)
		proof, rhs = e.instantiate(proof), e.instantiate(rhs)
		if e.hasMeta(proof) || kernel.Equal(rhs, t) || perm && (!termLess(e, rhs, t) || s.ordersLinear(t)) {
			e.undo(mk)
			continue
		}
		s.step(s.ruleName(r), t, rhs)
		s.use(r)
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
		s.e.c.poll()
		u, h := s.rewriteTop(cur, true)
		if h == nil {
			if u, h = s.ctorEq(cur); h != nil {
				s.step("constructors", cur, u)
			} else if u, h = s.cancel(cur); h == nil {
				break
			}
		}
		proof = iffTrans(p, cur, u, proof, h)
		v, q := s.propCongr(u)
		proof = iffTrans(p, u, v, proof, q)
		cur = v
	}
	if u, h := s.decided(cur); h != nil {
		proof, cur = iffTrans(p, cur, u, proof, h), u
	}
	return cur, proof
}

// discharge proves the hypotheses among the parameters of a rule that
// its match left open, by simp, or by a hypothesis in scope. Other
// parameters must have been determined.
func (s *simpRun) discharge(params []*kernel.Expr) bool {
	e := s.e
	for _, m := range params {
		if !e.hasMeta(e.instantiate(m)) {
			continue
		}
		ty := e.instantiate(m.Type())
		if e.hasMeta(ty) || !e.isProp(&syntax.Name{}, ty) {
			return false
		}
		var proof *kernel.Expr
		for i := len(e.scope) - 1; i >= 0 && proof == nil; i-- {
			if x := e.scope[i].fvar; x != nil && e.isDefEq(s.pos, x.Type(), ty) {
				proof = x
			}
		}
		if proof == nil && s.depth < maxSimpDepth {
			s.depth++
			q, h := s.prop(ty)
			s.depth--
			if h != nil && isPrelude(q, "True") {
				proof = kernel.App(kernel.Proj(kernel.MkName(preludePath, "Iff"), 1, h), preludeConst("True.Intro"))
			}
		}
		if proof == nil || !e.unify(s.pos, m, proof) {
			return false
		}
	}
	return true
}

// ordersLinear reports whether the linear normal form orders the terms
// of t, so that permutation rules leave it alone.
func (s *simpRun) ordersLinear(t *kernel.Expr) bool {
	if _, ok := s.e.c.env.Lookup(kernel.MkName(preludePath, "Term", "NormEq")); !ok {
		return false
	}
	kind := s.linArith(s.e.inferType(s.pos, t))
	return kind != "" && isLinearHead(t, kind)
}

// permutation reports whether an equation only permutes its parameters,
// as x + y == y + x: its sides have the same shape, with metavariables
// in the places of parameters.
func (s *simpRun) permutation(lhs, rhs *kernel.Expr) bool {
	var shape func(a, b *kernel.Expr) bool
	shape = func(a, b *kernel.Expr) bool {
		if s.e.metaOf(a) != nil && s.e.metaOf(b) != nil {
			return true
		}
		if a.Kind() != b.Kind() {
			return false
		}
		switch a.Kind() {
		case kernel.KApp:
			return shape(a.Fn(), b.Fn()) && shape(a.Arg(), b.Arg())
		}
		return kernel.Equal(a, b)
	}
	return !kernel.Equal(lhs, rhs) && shape(lhs, rhs)
}

// termLess is a total order of terms, by size, then by their printing,
// under which a permutation rule must decrease.
func termLess(e *elab, a, b *kernel.Expr) bool {
	sa, sb := termSize(a), termSize(b)
	if sa != sb {
		return sa < sb
	}
	return e.str(a) < e.str(b)
}

func termSize(t *kernel.Expr) int {
	n := 0
	forEachExpr(t, func(*kernel.Expr) bool { n++; return true })
	return n
}

// cases rewrites the major premise of T.CasesOn(motive, z, minors…) whose
// motive is constant, as an equation's switch p(x) {…}, by CongrArg; and
// if it is a constructor then, takes the case, by computation.
func (s *simpRun) cases(t, A *kernel.Expr, l *kernel.Level) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	f, args := kernel.AppArgs(t)
	if !isCasesApp(t) {
		return t, nil
	}
	d, ok := e.c.env.Lookup(f.ConstName().Prefix())
	if !ok {
		return t, nil
	}
	ii, ok := d.Inductive()
	if !ok || ii.NumIndices > 0 || len(args) < ii.NumParams+2+len(ii.Ctors) {
		return t, nil
	}
	np := ii.NumParams
	motive := args[np]
	if motive.Kind() != kernel.KLam || motive.Body().HasLooseBVars() {
		return t, nil
	}
	cur, proof := t, (*kernel.Expr)(nil)
	if z2, h := s.term(args[np+1]); h != nil {
		zty := e.inferType(s.pos, args[np+1])
		x := kernel.NewLocal("z", kernel.BDefault, zty)
		rebuilt := slices.Clone(args)
		rebuilt[np+1] = x
		fn := kernel.LamOver([]*kernel.Expr{x}, kernel.App(f, rebuilt...))
		rebuilt[np+1] = z2
		cur = kernel.App(f, rebuilt...)
		proof = kernel.App(preludeConst("CongrArg", e.sortOfType(s.pos, zty), l), zty, A, args[np+1], z2, fn, h)
		s.step("congruence", t, cur)
	}
	if _, cargs := kernel.AppArgs(cur); true {
		zf, _ := kernel.AppArgs(e.whnf(s.pos, cargs[np+1]))
		if zf.Kind() == kernel.KConst {
			if cd, ok := e.c.env.Lookup(zf.ConstName()); ok {
				if _, isCtor := cd.Ctor(); isCtor {
					if r, err := e.tc.WHNFCore(cur); err == nil && !kernel.Equal(r, cur) {
						s.step("cases", cur, r)
						refl := kernel.App(preludeConst("Eq.Refl", l), A, cur)
						proof = eqTrans(A, l, t, cur, r, proof, refl)
						cur = r
					}
				}
			}
		}
	}
	return cur, proof
}

// ground computes a closed natural number expression, as 2 + 3, to its
// literal, with Eq.Refl as proof.
func (s *simpRun) ground(t, A *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	if t.HasFVar() || t.Kind() == kernel.KNatLit || !e.isDefEq(s.pos, A, natType) {
		return t, nil
	}
	f, _ := kernel.AppArgs(t)
	if f.Kind() != kernel.KConst {
		return t, nil
	}
	switch f.ConstName().String() {
	case `"std/prelude".Nat.Add`, `"std/prelude".Nat.Sub`, `"std/prelude".Nat.Mul`, `"std/prelude".Nat.Div`, `"std/prelude".Nat.Mod`, `"std/prelude".Nat.Pow`:
	default:
		return t, nil
	}
	w := e.whnf(s.pos, t)
	if w.Kind() != kernel.KNatLit {
		return t, nil
	}
	s.step("arithmetic", t, w)
	return w, kernel.App(preludeConst("Eq.Refl", kernel.LNum(1)), natType, t)
}

// decided rewrites a closed decidable proposition to True or False, by
// evaluating its decision.
func (s *simpRun) decided(p *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	if p.HasFVar() || isPrelude(p, "True") || isPrelude(p, "False") {
		return p, nil
	}
	mk := e.mark()
	_, inst, _ := e.resolveNow(s.pos, "Decidable", p)
	if inst == nil {
		e.undo(mk)
		return p, nil
	}
	inst = e.instantiate(inst)
	w := e.whnf(s.pos, kernel.App(preludeConst("decide"), p, inst))
	refl := func(b string) *kernel.Expr {
		return kernel.App(preludeConst("Eq.Refl", kernel.LNum(1)), boolType, preludeConst("Bool."+b))
	}
	switch {
	case isPrelude(w, "Bool.true"):
		s.step("decide", p, preludeConst("True"))
		return preludeConst("True"), kernel.App(preludeConst("IffTrueIntro"), p, kernel.App(preludeConst("OfDecideEqTrue"), p, inst, refl("true")))
	case isPrelude(w, "Bool.false"):
		s.step("decide", p, preludeConst("False"))
		return preludeConst("False"), kernel.App(preludeConst("IffFalseIntro"), p, kernel.App(preludeConst("OfDecideEqFalse"), p, inst, refl("false")))
	}
	e.undo(mk)
	return p, nil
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
		return s.implication(p)
	case p.Kind() == kernel.KPi:
		return s.forall(p)
	case isPrelude(f, "Exists") && len(args) == 2 && args[1].Kind() == kernel.KLam:
		return s.exists(p, f, args[0], args[1])
	}
	q, h := s.term(p)
	if h == nil {
		return p, nil
	}
	return q, kernel.App(preludeConst("IffOfEq"), p, q, h)
}

// under runs f with the local x in scope. If x is a proof, it serves
// the discharge of hypotheses, and the memo is set aside, since terms may
// simplify further with it.
func (s *simpRun) under(x *kernel.Expr, f func()) {
	e := s.e
	saved, memo := e.scope, s.memo
	e.scope = append(slices.Clone(e.scope), binding{name: x.Name(), fvar: x})
	if e.isProp(&syntax.Name{}, x.Type()) {
		s.memo = map[*kernel.Expr]simpResult{}
	}
	defer func() { e.scope, s.memo = saved, memo }()
	f()
}

// implication rewrites a -> b: b with the rewritten a as a hypothesis,
// by ImpCongrCtx, unless the result would mention it.
func (s *simpRun) implication(p *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	a, b := p.Type(), p.Body()
	a2, ha := s.prop(a)
	hx := kernel.NewLocal(p.Name(), kernel.BDefault, a2)
	var b2, hb *kernel.Expr
	s.under(hx, func() { b2, hb = s.prop(b) })
	if hb != nil && occurs(hx, b2) {
		b2, hb = s.prop(b)
	}
	if ha == nil && hb == nil {
		return p, nil
	}
	if hb == nil {
		b2, hb = b, kernel.App(preludeConst("IffRefl"), b)
	}
	if ha == nil {
		ha = kernel.App(preludeConst("IffRefl"), a)
	}
	q := kernel.Pi(p.Name(), p.Info(), a2, b2)
	return q, kernel.App(preludeConst("ImpCongrCtx"), a, b, a2, b2, ha, e.lamOver([]*kernel.Expr{hx}, hb))
}

// forall rewrites the body of forall(x A) p(x), by ForallCongr.
func (s *simpRun) forall(p *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	A := p.Type()
	x := kernel.NewLocal(p.Name(), kernel.BDefault, A)
	body := kernel.Instantiate(p.Body(), x)
	var q, h *kernel.Expr
	s.under(x, func() { q, h = s.prop(body) })
	if h == nil {
		return p, nil
	}
	xs := []*kernel.Expr{x}
	u := e.sortOfType(s.pos, A)
	proof := kernel.App(preludeConst("ForallCongr", u), A, e.lamOver(xs, body), e.lamOver(xs, q), e.lamOver(xs, h))
	return kernel.Pi(p.Name(), p.Info(), A, e.abstract(q, x)), proof
}

// exists rewrites the body of exists(x A) p(x), whose predicate pred is
// a function literal, by ExistsCongr.
func (s *simpRun) exists(p, f, A, pred *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	x := kernel.NewLocal(pred.Name(), kernel.BDefault, A)
	body := kernel.Instantiate(pred.Body(), x)
	var q, h *kernel.Expr
	s.under(x, func() { q, h = s.prop(body) })
	if h == nil {
		return p, nil
	}
	xs := []*kernel.Expr{x}
	Q := e.lamOver(xs, q)
	u := e.sortOfType(s.pos, A)
	return kernel.App(f, A, Q), kernel.App(preludeConst("ExistsCongr", u), A, pred, Q, e.lamOver(xs, h))
}

// lambda rewrites the body of the function literal t, by Funext.
func (s *simpRun) lambda(t *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := s.e
	funext := kernel.MkName(preludePath, "Funext")
	if _, ok := e.c.env.Lookup(funext); !ok {
		return t, nil // in the prelude
	}
	A := t.Type()
	x := kernel.NewLocal(t.Name(), kernel.BDefault, A)
	body := kernel.Instantiate(t.Body(), x)
	var b2, h *kernel.Expr
	s.under(x, func() { b2, h = s.term(body) })
	if h == nil {
		return t, nil
	}
	xs := []*kernel.Expr{x}
	Bx := e.inferType(s.pos, body)
	u, v := e.sortOfType(s.pos, A), e.sortOfType(s.pos, Bx)
	g := kernel.Lam(t.Name(), t.Info(), A, e.abstract(b2, x))
	return g, kernel.App(kernel.Const(funext, u, v), A, e.lamOver(xs, Bx), t, g, e.lamOver(xs, h))
}

// simpTactic runs simp at its locations.
func (e *elab) simpTactic(st *proofState, t *syntax.Simp) {
	if t.Suggest {
		e.simpUsed = &simpUsage{seen: map[string]bool{}}
		defer func() { e.simpUsed = nil }()
	}
	ok := e.atLocations(st, t.At, ruleNames(t.Lemmas), func(id *syntax.Ident) {
		if id == nil {
			e.simpTarget(st, t)
		} else {
			e.simpHyp(st, t, id)
		}
	})
	if !ok {
		e.tfail(st, t.Pos(), "simp made no progress")
	}
	if u := e.simpUsed; u != nil {
		e.c.diags.Notef(t.Pos(), "%s", simpOnlyCall(u, t.At))
	}
}

// simpOnlyCall is the call that simp? suggests: simp only with the
// rules used, declarations first, and the location of the call.
func simpOnlyCall(u *simpUsage, at *syntax.Location) string {
	call := "simp only " + strings.Join(append(slices.Clone(u.decls), u.hyps...), ", ")
	switch {
	case at == nil:
	case at.All:
		call += " at *"
	default:
		var items []string
		for _, it := range at.Items {
			if it.Name == nil {
				items = append(items, "|-")
			} else {
				items = append(items, it.Name.Name)
			}
		}
		call += " at " + strings.Join(items, ", ")
	}
	return "try this: " + strings.TrimSpace(call)
}

// simpTarget runs simp on the target.
func (e *elab) simpTarget(st *proofState, t *syntax.Simp) {
	g := st.goals[0]
	s := &simpRun{e: e, st: st, pos: t.Pos(), rules: map[string][]simpRule{}, memo: map[*kernel.Expr]simpResult{}, used: e.simpUsed}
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
		label := pathLabel(x)
		if obj := e.simpObject(x); obj != nil {
			e.recordObject(x, obj)
			switch obj.Kind {
			case ObjFunc:
				eqs := e.unfoldEquations(obj)
				for _, eq := range eqs {
					s.add(simpRule{name: eq.KName, label: label})
				}
				if len(eqs) == 0 {
					s.add(simpRule{isDef: obj, label: label})
				}
				continue
			case ObjTheorem, ObjAxiom:
				s.add(simpRule{name: obj.KName, label: label})
				continue
			}
		}
		h, _ := e.elab(x, nil)
		h = e.instantiate(h)
		_, local := x.(*syntax.Name)
		if label == "" {
			label = e.str(h)
		}
		s.add(simpRule{term: h, label: label, hyp: local})
	}
	if t.Star.IsValid() {
		for _, b := range e.scope {
			if b.fvar != nil && b.v == nil && e.isProp(&syntax.Name{}, b.fvar.Type()) {
				s.add(simpRule{term: b.fvar, label: b.name, hyp: true})
			}
		}
	}
}

// pathLabel returns x as written, if it is a name or a selector of one,
// or "".
func pathLabel(x syntax.Expr) string {
	switch x := x.(type) {
	case *syntax.Name:
		return x.Name
	case *syntax.Select:
		if p := pathLabel(x.X); p != "" {
			return p + "." + x.Sel.Name
		}
	}
	return ""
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

// simpHyp runs simp at the hypothesis id: it is replaced by its
// simplified form, through Iff.mp, and closes the goal if that is False.
func (e *elab) simpHyp(st *proofState, t *syntax.Simp, id *syntax.Ident) {
	g := st.goals[0]
	var hyp *kernel.Expr
	k := -1
	for j := len(g.scope) - 1; j >= 0; j-- {
		if g.scope[j].name == id.Name {
			hyp, k = g.scope[j].fvar, j
			break
		}
	}
	if hyp == nil {
		e.tfail(st, id.Pos(), "%s is not in the context", id.Name)
	}
	s := &simpRun{e: e, st: st, pos: t.Pos(), rules: map[string][]simpRule{}, memo: map[*kernel.Expr]simpResult{}, used: e.simpUsed}
	var q, h *kernel.Expr
	e.inGoal(g, func() {
		e.scope = slices.Delete(e.scope, k, k+1) // not a rule for itself
		s.collect(t)
		q, h = s.prop(e.instantiate(hyp.Type()))
	})
	if h == nil {
		e.tfail(st, id.Pos(), "simp made no progress at %s", id.Name)
	}
	p := kernel.App(kernel.Proj(kernel.MkName(preludePath, "Iff"), 0, h), hyp)
	if isPrelude(q, "False") {
		target := e.target(g)
		x := kernel.NewLocal("h", kernel.BDefault, q)
		motive := kernel.LamOver([]*kernel.Expr{x}, target)
		e.close(st, kernel.App(preludeConst("False.Rec", e.sortOf(&syntax.Name{}, target)), motive, p))
		return
	}
	e.have(st, id.Name, q, p, id.Pos())
	ng := st.goals[0]
	ng.scope = slices.Delete(slices.Clone(ng.scope), k, k+1)
}
