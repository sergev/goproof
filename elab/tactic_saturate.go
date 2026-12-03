package elab

import (
	"fmt"
	"math/big"
	"slices"
	"sort"

	"goproof/kernel"
	"goproof/syntax"
)

// saturate (§7.8) reasons forward. Its facts, the hypotheses and what
// the rules derive from them, grow to a fixpoint; then the goal is
// proved from them: split at && and introduced at !, closed by a fact,
// by a contradiction, or by linarith, and else by cases on a derived
// disjunction, saturating each case again. A rule is a @forward theorem
// or axiom, a listed lemma, or a hypothesis of function type. Each fact
// carries its proof, so the result is a term for the kernel.

const (
	defaultSaturateDepth = 3      // case splits on a path
	maxSaturateDepth     = 8      //
	maxSatFacts          = 2000   // facts of one run
	maxSatRounds         = 16     // rounds of the fixpoint
	maxSatMatches        = 200000 // unifications of one run
	maxRefuteRounds      = 2      // rounds of a refutation
)

// satRule is a rule: a constant, with its level parameters, or a term.
type satRule struct {
	name string
	c    *kernel.Expr // a constant without levels, or a term
	lps  []string
	ty   *kernel.Expr // for a term
}

// satParam is a parameter of an opened rule.
type satParam struct {
	m, ty *kernel.Expr
	prop  bool
}

// satShared is the state of a run that all its cases share.
type satShared struct {
	e       *elab
	st      *proofState
	pos     syntax.Pos
	rules   []satRule
	matches int
	fired   map[string]int
	locals  map[string][]*kernel.Expr // by type
	full    bool                      // a bound was reached
}

// satRun is the state of one case: its facts.
type satRun struct {
	*satShared
	facts  []fact
	keys   map[string]bool
	byHead map[string][]int
	ors    []int                   // the facts that are disjunctions
	split  map[int]bool            // the disjunctions split on the path
	nested bool                    // within the refutation of an equation
	cache  map[string]*kernel.Expr // linarith and refutations, by target and facts
}

func (r *satRun) clone() *satRun {
	c := &satRun{satShared: r.satShared, facts: slices.Clone(r.facts), keys: map[string]bool{}, byHead: map[string][]int{}, ors: slices.Clone(r.ors), split: map[int]bool{}, nested: r.nested, cache: map[string]*kernel.Expr{}}
	for k := range r.keys {
		c.keys[k] = true
	}
	for k, v := range r.byHead {
		c.byHead[k] = slices.Clone(v)
	}
	for k := range r.split {
		c.split[k] = true
	}
	for k, v := range r.cache {
		c.cache[k] = v // the case has the facts and locals of r, and more
	}
	return c
}

func (e *elab) saturateTactic(st *proofState, t *syntax.Saturate) {
	depth := defaultSaturateDepth
	for _, o := range t.Options {
		if o.Key.Name == "depth" {
			lit, ok := o.Value.(*syntax.IntLit)
			if !ok || lit.Value.Cmp(big.NewInt(0)) < 0 || lit.Value.Cmp(big.NewInt(maxSaturateDepth)) > 0 {
				e.tfail(st, o.Value.Pos(), "saturate: depth must be a literal from 0 to %d", maxSaturateDepth)
			}
			depth = int(lit.Value.Int64())
		}
	}
	g := st.goals[0]
	var proof *kernel.Expr
	e.inGoal(g, func() {
		var lemmas []satRule
		for _, x := range t.Lemmas {
			if obj := e.simpObject(x); obj != nil && (obj.Kind == ObjTheorem || obj.Kind == ObjAxiom) {
				lemmas = append(lemmas, e.constRule(obj.KName))
				continue
			}
			h, _ := e.elab(x, nil)
			h = e.instantiate(h)
			lemmas = append(lemmas, satRule{name: e.str(h), c: h, ty: e.instantiate(e.inferType(x.Pos(), h))})
		}
		r := e.newSatRun(st, t.Pos(), lemmas)
		r.saturate()
		target := e.instantiate(e.target(g))
		if proof = r.prove(target, depth); proof == nil {
			e.tfailNotes(st, t.Pos(), r.failureNotes(), "saturate could not prove %s", e.str(target))
		}
	})
	e.close(st, proof)
}

// saturateProve proves the proposition ty with saturate, at the default
// depth, for a hole of "..." (§5.6); nil if it cannot.
func (e *elab) saturateProve(pos syntax.Pos, ty *kernel.Expr) *kernel.Expr {
	st := &proofState{}
	var proof *kernel.Expr
	e.attempt(st, func() {
		r := e.newSatRun(st, pos, nil)
		r.saturate()
		proof = r.prove(ty, defaultSaturateDepth)
	})
	return proof
}

func (e *elab) constRule(n kernel.Name) satRule {
	d, _ := e.c.env.Lookup(n)
	return satRule{name: n.Last(), c: kernel.Const(n), lps: d.LevelParams()}
}

// newSatRun starts a run with the hypotheses in scope as facts, and the
// @forward rules, the lemmas, and the hypotheses of function type as
// rules.
func (e *elab) newSatRun(st *proofState, pos syntax.Pos, lemmas []satRule) *satRun {
	sh := &satShared{e: e, st: st, pos: pos, fired: map[string]int{}, locals: map[string][]*kernel.Expr{}}
	for _, n := range e.c.forwardSet() {
		sh.rules = append(sh.rules, e.constRule(n))
	}
	sh.rules = append(sh.rules, lemmas...)
	r := &satRun{satShared: sh, keys: map[string]bool{}, byHead: map[string][]int{}, split: map[int]bool{}, cache: map[string]*kernel.Expr{}}
	for _, b := range e.scope {
		x := b.fvar
		if x == nil || e.metaOf(x) != nil {
			continue
		}
		ty := e.instantiate(x.Type())
		if !e.isPropType(pos, ty) {
			continue
		}
		if ty.Kind() == kernel.KPi {
			sh.rules = append(sh.rules, satRule{name: b.name, c: x, ty: ty})
		}
		r.add(x, ty, 0)
	}
	return r
}

// headKey indexes a proposition by its head: a constant, or a local.
func headKey(t *kernel.Expr) string {
	f, _ := kernel.AppArgs(t)
	switch f.Kind() {
	case kernel.KConst:
		return f.ConstName().String()
	case kernel.KFVar:
		return fmt.Sprint("fvar ", f.ID())
	}
	return ""
}

// add adds a fact, its parts if it is a conjunction, and its symmetric
// form if it is an equation or inequation.
func (r *satRun) add(p, t *kernel.Expr, depth int) bool {
	e := r.e
	p, t = e.instantiate(p), e.instantiate(t)
	k := t.String()
	if r.keys[k] {
		return false
	}
	if len(r.facts) >= maxSatFacts {
		r.full = true
		return false
	}
	r.keys[k] = true
	i := len(r.facts)
	r.facts = append(r.facts, fact{p, t})
	h := headKey(t)
	r.byHead[h] = append(r.byHead[h], i)
	if s, ok := e.symmFact(r.pos, p, t); ok {
		r.add(s.proof, s.ty, depth+1)
	}
	if depth < maxFactDepth {
		f, args := kernel.AppArgs(e.whnf(r.pos, t))
		switch {
		case isPrelude(f, "And") && len(args) == 2:
			r.add(kernel.Proj(f.ConstName(), 0, p), args[0], depth+1)
			r.add(kernel.Proj(f.ConstName(), 1, p), args[1], depth+1)
		case isPrelude(f, "Or") && len(args) == 2:
			r.ors = append(r.ors, i)
		}
	}
	return true
}

// saturate fires the rules to a fixpoint, or until a bound.
func (r *satRun) saturate() { r.rounds(maxSatRounds) }

func (r *satRun) rounds(n int) {
	for range n {
		n := len(r.facts)
		for _, rule := range r.rules {
			r.e.c.poll()
			r.fire(rule)
		}
		if len(r.facts) == n || r.full {
			return
		}
	}
	if n == maxSatRounds {
		r.full = true
	}
}

// open applies a rule to metavariables for all its parameters, as its
// type is written.
func (r *satRun) open(rule satRule) (*kernel.Expr, []satParam, *kernel.Expr) {
	e := r.e
	f, ty := rule.c, rule.ty
	if ty == nil {
		var ls []*kernel.Level
		for _, p := range rule.lps {
			ls = append(ls, e.newLevelMeta(r.pos, p, "a level of "+rule.name))
		}
		f = kernel.Const(rule.c.ConstName(), ls...)
		ty = e.typeOfConst(f)
	}
	var ps []satParam
	for {
		ty = e.instantiate(ty)
		if ty.Kind() != kernel.KPi {
			return f, ps, ty
		}
		m := e.newMeta(ty.Type(), r.pos, "_", "an argument of "+rule.name)
		ps = append(ps, satParam{m: m, ty: ty.Type(), prop: e.isPropType(r.pos, ty.Type())})
		f, ty = kernel.App(f, m), kernel.Instantiate(ty.Body(), m)
	}
}

// premiseKind classifies a premise: an equation, an inequation, a
// comparison, or another fact.
func (r *satRun) premiseKind(t *kernel.Expr) string {
	f, args := kernel.AppArgs(t)
	switch {
	case isPrelude(f, "Eq"):
		return "eq"
	case isPrelude(f, "Not") && len(args) == 1:
		if g, _ := kernel.AppArgs(args[0]); isPrelude(g, "Eq") {
			return "ne"
		}
	}
	if k, _, _, _ := r.e.cmp(t); k != "" {
		return "arith"
	}
	return "fact"
}

func (r *satRun) assigned(m *kernel.Expr) bool { return r.e.metaValue(r.e.metaOf(m)) != nil }

// fire derives the conclusions of a rule whose premises the facts match.
// Premises that are equations, inequations, or comparisons may also be
// proved once the others are matched.
func (r *satRun) fire(rule satRule) {
	e := r.e
	mk := e.mark()
	defer e.undo(mk)
	f, ps, concl := r.open(rule)
	var prems []int
	for i, p := range ps {
		if p.prop {
			prems = append(prems, i)
		}
	}
	var rec func(i int)
	rec = func(i int) {
		if r.matches >= maxSatMatches {
			r.full = true
			return
		}
		if i == len(prems) {
			r.complete(rule, f, ps, concl)
			return
		}
		p := ps[prems[i]]
		if r.assigned(p.m) {
			rec(i + 1)
			return
		}
		t := e.instantiate(p.ty)
		kind := r.premiseKind(t)
		if h := headKey(t); h != "" {
			cands := r.byHead[h]
			for _, j := range cands[:len(cands):len(cands)] {
				r.matches++
				mk := e.mark()
				if e.unify(r.pos, r.facts[j].ty, t) && e.unify(r.pos, p.m, r.facts[j].proof) {
					rec(i + 1)
				}
				e.undo(mk)
			}
		}
		if kind != "fact" {
			rec(i + 1) // proved later, if at all
		}
	}
	rec(0)
}

// complete gives the parameters that no premise determined each local
// of their type, proves the premises left, and adds the conclusion.
func (r *satRun) complete(rule satRule, f *kernel.Expr, ps []satParam, concl *kernel.Expr) {
	e := r.e
	mk := e.mark()
	defer e.undo(mk)
	var vars []satParam
	for _, p := range ps {
		if !p.prop && !r.assigned(p.m) {
			vars = append(vars, p)
		}
	}
	var each func(i int)
	each = func(i int) {
		if r.matches >= maxSatMatches {
			r.full = true
			return
		}
		if i < len(vars) {
			for _, x := range r.localsOf(e.instantiate(vars[i].ty)) {
				r.matches++
				mk := e.mark()
				if e.unify(r.pos, vars[i].m, x) {
					each(i + 1)
				}
				e.undo(mk)
			}
			return
		}
		mk := e.mark()
		defer e.undo(mk)
		for _, p := range ps {
			if !p.prop || r.assigned(p.m) {
				continue
			}
			t := e.instantiate(p.ty)
			if e.hasMeta(t) {
				return
			}
			pr := r.discharge(t)
			if pr == nil || !e.unify(r.pos, p.m, pr) {
				return
			}
		}
		c, pf := e.instantiate(concl), e.instantiate(f)
		if e.hasMeta(c) || e.hasMeta(pf) {
			return
		}
		if r.add(pf, c, 0) {
			r.fired[rule.name]++
		}
	}
	each(0)
}

// localsOf returns the locals in scope of the type ty, which has no
// metavariables, or none.
func (r *satRun) localsOf(ty *kernel.Expr) []*kernel.Expr {
	e := r.e
	if e.hasMeta(ty) {
		return nil
	}
	key := fmt.Sprint(ty.String(), " ", len(e.scope))
	if xs, ok := r.locals[key]; ok {
		return xs
	}
	var xs []*kernel.Expr
	for _, b := range e.scope {
		if x := b.fvar; x != nil && e.metaOf(x) == nil && e.isDefEq(r.pos, e.instantiate(x.Type()), ty) {
			xs = append(xs, x)
		}
	}
	r.locals[key] = xs
	return xs
}

// discharge proves a premise that no fact matched: an equation by rfl or
// linarith, an inequation by refuting the equation, a comparison by
// linarith.
func (r *satRun) discharge(t *kernel.Expr) *kernel.Expr {
	e := r.e
	if p := r.lookup(t); p != nil {
		return p
	}
	switch r.premiseKind(t) {
	case "eq":
		if p := r.rfl(t); p != nil {
			return p
		}
		return r.linarith(t)
	case "arith":
		return r.linarith(t)
	case "ne":
		if r.nested {
			return nil
		}
		_, args := kernel.AppArgs(t)
		key := "ne " + t.String()
		if p, ok := r.cache[key]; ok {
			return p
		}
		eq := e.instantiate(args[0])
		p := r.under(eq, func(c *satRun) *kernel.Expr {
			c.nested = true
			c.rounds(maxRefuteRounds)
			return c.proveFalse(0)
		})
		r.cache[key] = p
		return p
	}
	return nil
}

// rfl proves a == b if a and b are definitionally equal.
func (r *satRun) rfl(t *kernel.Expr) *kernel.Expr {
	f, args := kernel.AppArgs(t)
	if !isPrelude(f, "Eq") || len(args) != 3 || !r.e.isDefEq(r.pos, args[1], args[2]) {
		return nil
	}
	return kernel.App(preludeConst("Eq.Refl", f.Levels()...), args[0], args[1])
}

// lookup returns the proof of a fact that t unifies with, or nil.
func (r *satRun) lookup(t *kernel.Expr) *kernel.Expr {
	e := r.e
	for _, j := range r.byHead[headKey(t)] {
		mk := e.mark()
		if e.unify(r.pos, r.facts[j].ty, t) {
			return r.facts[j].proof
		}
		e.undo(mk)
	}
	return nil
}

// linarith proves t, a comparison or False, from the comparisons among
// the facts; nil if it cannot.
func (r *satRun) linarith(t *kernel.Expr) *kernel.Expr {
	e := r.e
	var extra []*kernel.Expr
	for _, f := range r.facts {
		if f.proof.Kind() == kernel.KFVar {
			continue // in scope
		}
		if k, _, _, _ := e.cmp(e.negated(f.ty)); k != "" {
			extra = append(extra, f.proof)
		}
	}
	key := fmt.Sprint(t.String(), " ", len(extra), " ", len(e.scope))
	if p, ok := r.cache[key]; ok {
		return p
	}
	var proof *kernel.Expr
	if !e.attempt(r.st, func() { proof = e.instantiate(e.linarith(r.st, r.pos, t, extra)) }) {
		proof = nil
	}
	r.cache[key] = proof
	return proof
}

// under proves False, or another target, with a new hypothesis of the
// proposition t, in a case of its own; it returns the function of the
// hypothesis, or nil.
func (r *satRun) under(t *kernel.Expr, f func(c *satRun) *kernel.Expr) *kernel.Expr {
	e := r.e
	h := kernel.NewLocal("this", kernel.BDefault, t)
	e.push("this", h)
	defer e.pop(1)
	c := r.clone()
	c.add(h, t, 0)
	body := f(c)
	if body == nil {
		return nil
	}
	return kernel.LamOver([]*kernel.Expr{h}, e.instantiate(body))
}

// prove proves t from the facts, saturated, with up to splits case
// splits; nil if it cannot.
func (r *satRun) prove(t *kernel.Expr, splits int) *kernel.Expr {
	e := r.e
	t = e.instantiate(t)
	if p := r.lookup(t); p != nil {
		return p
	}
	if isPrelude(t, "False") {
		return r.proveFalse(splits)
	}
	w := e.whnf(r.pos, t)
	f, args := kernel.AppArgs(w)
	switch {
	case isPrelude(f, "And") && len(args) == 2:
		a := r.prove(args[0], splits)
		if a == nil {
			return nil
		}
		b := r.prove(args[1], splits)
		if b == nil {
			return nil
		}
		return kernel.App(preludeConst("And.Mk"), args[0], args[1], a, b)
	case isPrelude(w, "False"):
		return r.proveFalse(splits)
	case w.Kind() == kernel.KPi && e.isPropType(r.pos, w.Type()) && !w.Body().HasLooseBVars():
		// An implication or a negation: assume its premise.
		return r.under(w.Type(), func(c *satRun) *kernel.Expr {
			c.saturate()
			return c.prove(w.Body(), splits)
		})
	case isPrelude(f, "Or") && len(args) == 2:
		if p := r.prove(args[0], 0); p != nil {
			return kernel.App(preludeConst("Or.Inl"), args[0], args[1], p)
		}
		if p := r.prove(args[1], 0); p != nil {
			return kernel.App(preludeConst("Or.Inr"), args[0], args[1], p)
		}
	}
	if p := r.rfl(t); p != nil {
		return p
	}
	if k, _, _, _ := e.cmp(t); k != "" {
		if p := r.linarith(t); p != nil {
			return p
		}
	}
	return r.cases(t, splits)
}

// proveFalse finds a contradiction among the facts: P and !P, a != a, or
// comparisons that linarith refutes, or else in each case of a
// disjunction.
func (r *satRun) proveFalse(splits int) *kernel.Expr {
	e := r.e
	for i := 0; i < len(r.facts); i++ {
		fa := r.facts[i]
		if isPrelude(fa.ty, "False") {
			return fa.proof
		}
		var p *kernel.Expr
		if g, args := kernel.AppArgs(fa.ty); isPrelude(g, "Not") && len(args) == 1 {
			p = args[0]
		} else if fa.ty.Kind() == kernel.KPi && isPrelude(fa.ty.Body(), "False") {
			p = fa.ty.Type()
		} else {
			continue
		}
		p = e.instantiate(p)
		q := r.lookup(p)
		if q == nil {
			q = r.rfl(p)
		}
		if q != nil {
			return kernel.App(fa.proof, q)
		}
	}
	if p := r.linarith(preludeConst("False")); p != nil {
		return p
	}
	return r.cases(preludeConst("False"), splits)
}

// cases proves t by cases on a disjunction among the facts, each case
// saturated again.
func (r *satRun) cases(t *kernel.Expr, splits int) *kernel.Expr {
	if splits <= 0 {
		return nil
	}
	e := r.e
	for _, i := range slices.Clone(r.ors) {
		if r.split[i] {
			continue
		}
		d := r.facts[i]
		_, args := kernel.AppArgs(e.whnf(r.pos, d.ty))
		a, b := e.instantiate(args[0]), e.instantiate(args[1])
		branch := func(side *kernel.Expr) *kernel.Expr {
			return r.under(side, func(c *satRun) *kernel.Expr {
				c.split[i] = true
				c.saturate()
				return c.prove(t, splits-1)
			})
		}
		pa := branch(a)
		if pa == nil {
			continue
		}
		pb := branch(b)
		if pb == nil {
			continue
		}
		x := kernel.NewLocal("_", kernel.BDefault, kernel.App(preludeConst("Or"), a, b))
		motive := kernel.LamOver([]*kernel.Expr{x}, t)
		return kernel.App(preludeConst("Or.Rec"), a, b, motive, pa, pb, d.proof)
	}
	return nil
}

// failureNotes lists the facts that the rules derived, and with -v the
// rules fired.
func (r *satRun) failureNotes() []string {
	e := r.e
	var notes []string
	if r.full {
		notes = append(notes, "a bound was reached")
	}
	n := 0
	for _, f := range r.facts {
		if f.proof.Kind() == kernel.KFVar {
			continue
		}
		if n++; n > maxVerboseNotes {
			notes = append(notes, "…")
			break
		}
		notes = append(notes, "fact: "+e.str(f.ty))
	}
	if e.c.conf.Verbose {
		names := make([]string, 0, len(r.fired))
		for n := range r.fired {
			names = append(names, n)
		}
		sort.Strings(names)
		for _, n := range names {
			notes = append(notes, fmt.Sprintf("rule %s: %d facts", n, r.fired[n]))
		}
	}
	return notes
}

// forwardRuleError checks the statement of a @forward rule: its
// conclusion, after its parameters, may not be an existential (§6.10).
func (c *checker) forwardRuleError(ty *kernel.Expr) string {
	for ty.Kind() == kernel.KPi {
		ty = ty.Body()
	}
	var bad func(t *kernel.Expr) bool
	bad = func(t *kernel.Expr) bool {
		f, args := kernel.AppArgs(t)
		switch {
		case isPrelude(f, "Exists"):
			return true
		case isPrelude(f, "And") || isPrelude(f, "Or"):
			return slices.ContainsFunc(args, bad)
		}
		return false
	}
	if bad(ty) {
		return "the conclusion of a rule may not be exists: state constructions as plain theorems or axioms"
	}
	return ""
}
