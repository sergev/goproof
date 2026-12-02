package elab

import (
	"slices"
	"strconv"

	"goproof/kernel"
	"goproof/syntax"
)

// Metavariables. A term metavariable is a free variable that the
// elaborator owns: the kernel sees a stuck free variable, and never sees
// it in a declaration, because every assignment is instantiated first.

// meta is a term metavariable.
type meta struct {
	fvar *kernel.Expr
	ctx  []*kernel.Expr // the locals in scope where it was created
	val  *kernel.Expr   // its assignment, or nil
	pos  syntax.Pos     // what created it, for messages
	what string         // as in "the implicit argument A of Cons"

	// A goal of a tactic proof (§7.1): only tactics assign it, never
	// unification.
	goal bool
	// A delayed assignment λ(dxs). dbody, made when dbody has no
	// unassigned metavariables left. Tactics that introduce locals use
	// it, since the goals in dbody are assigned later, with terms that
	// mention dxs.
	dxs   []*kernel.Expr
	dbody *kernel.Expr
}

// delayed records a delayed assignment on the trail.
type delayed struct{ m *meta }

// lmeta is a level metavariable: a level parameter named "?…".
type lmeta struct {
	name string
	val  *kernel.Level
	pos  syntax.Pos
	what string // as in "universe level u of List"
	hint string // as in "List[u: …]"
	id   int    // order of creation
}

// metaCtx holds the metavariables of one declaration.
type metaCtx struct {
	metas    map[uint64]*meta
	lmetas   map[string]*lmeta
	order    []*meta // in order of creation
	lorder   []*lmeta
	assigned int   // assignments in force: nothing to instantiate while 0
	trail    []any // the assigned *meta and *lmeta, for undo

	postponed []constraint // unification problems waiting for assignments
}

// newMeta returns a fresh metavariable of type ty, in the current scope.
// name is how it prints, as ?name.
func (e *elab) newMeta(ty *kernel.Expr, pos syntax.Pos, name, what string) *kernel.Expr {
	ctx := make([]*kernel.Expr, len(e.scope))
	for i, b := range e.scope {
		ctx[i] = b.fvar
	}
	return e.addMeta(ty, ctx, pos, name, what)
}

func (e *elab) addMeta(ty *kernel.Expr, ctx []*kernel.Expr, pos syntax.Pos, name, what string) *kernel.Expr {
	m := &meta{fvar: kernel.NewLocal("?"+name, kernel.BDefault, ty), ctx: ctx, pos: pos, what: what}
	if e.mctx.metas == nil {
		e.mctx.metas = map[uint64]*meta{}
	}
	e.mctx.metas[m.fvar.ID()] = m
	e.mctx.order = append(e.mctx.order, m)
	return m.fvar
}

// newLevelMeta returns a fresh level metavariable.
func (e *elab) newLevelMeta(pos syntax.Pos, name, what string) *kernel.Level {
	if e.mctx.lmetas == nil {
		e.mctx.lmetas = map[string]*lmeta{}
	}
	id := len(e.mctx.lorder) + 1
	m := &lmeta{name: "?" + name + "." + strconv.Itoa(id), pos: pos, what: what, id: id}
	e.mctx.lmetas[m.name] = m
	e.mctx.lorder = append(e.mctx.lorder, m)
	return kernel.LParam(m.name)
}

// metaOf returns the metavariable t, or nil.
func (e *elab) metaOf(t *kernel.Expr) *meta {
	if t.Kind() != kernel.KFVar {
		return nil
	}
	return e.mctx.metas[t.ID()]
}

// levelMetaOf returns the level metavariable l, or nil.
func (e *elab) levelMetaOf(l *kernel.Level) *lmeta {
	if l.Kind() != kernel.LevelParam {
		return nil
	}
	return e.mctx.lmetas[l.ParamName()]
}

func (e *elab) assign(m *meta, val *kernel.Expr) {
	m.val = val
	e.mctx.assigned++
	e.mctx.trail = append(e.mctx.trail, m)
}

// delay assigns m λ(xs). body, once body has no unassigned
// metavariables.
func (e *elab) delay(m *meta, xs []*kernel.Expr, body *kernel.Expr) {
	m.dxs, m.dbody = xs, body
	e.mctx.assigned++
	e.mctx.trail = append(e.mctx.trail, delayed{m})
}

// resolve makes the delayed assignment of m, if its body is complete.
func (e *elab) resolve(m *meta) {
	body := e.instantiate(m.dbody)
	if len(e.metas(body)) > 0 {
		return
	}
	e.assign(m, e.instantiate(kernel.LamOver(m.dxs, body)))
}

func (e *elab) assignLevel(m *lmeta, val *kernel.Level) {
	m.val = val
	e.mctx.assigned++
	e.mctx.trail = append(e.mctx.trail, m)
}

// mark is a state of the assignments, to go back to.
// The postponed problems are copied: retrying replaces the list, so a
// length would not find them again.
type mark struct {
	trail     int
	postponed []constraint
}

func (e *elab) mark() mark { return mark{len(e.mctx.trail), slices.Clone(e.mctx.postponed)} }

// undo goes back to the assignments at mk.
func (e *elab) undo(mk mark) {
	for _, x := range e.mctx.trail[mk.trail:] {
		switch m := x.(type) {
		case *meta:
			m.val = nil
		case *lmeta:
			m.val = nil
		case delayed:
			m.m.dxs, m.m.dbody = nil, nil
		}
		e.mctx.assigned--
	}
	e.mctx.trail = e.mctx.trail[:mk.trail]
	e.mctx.postponed = slices.Clone(mk.postponed)
}

// instantiate replaces the assigned metavariables of t by their values.
func (e *elab) instantiate(t *kernel.Expr) *kernel.Expr {
	if e.mctx.assigned == 0 || t == nil {
		return t
	}
	return mapExpr(t, map[*kernel.Expr]*kernel.Expr{}, func(x *kernel.Expr) *kernel.Expr {
		if m := e.metaOf(x); m != nil && e.metaValue(m) != nil {
			return e.instantiate(m.val)
		}
		// An assigned metavariable applied to arguments is β-reduced.
		if x.Kind() == kernel.KApp {
			f, args := kernel.AppArgs(x)
			if m := e.metaOf(f); m != nil && e.metaValue(m) != nil {
				r := e.instantiate(f)
				for _, a := range args {
					r = apply(r, e.instantiate(a))
				}
				return r
			}
		}
		return nil
	}, e.instLevel)
}

// metaValue returns the assignment of m, after resolving a delayed one.
func (e *elab) metaValue(m *meta) *kernel.Expr {
	if m.val == nil && m.dbody != nil {
		e.resolve(m)
	}
	return m.val
}

// instLevel replaces the assigned level metavariables of l.
func (e *elab) instLevel(l *kernel.Level) *kernel.Level {
	if e.mctx.assigned == 0 {
		return l
	}
	switch l.Kind() {
	case kernel.LevelParam:
		if m := e.levelMetaOf(l); m != nil && m.val != nil {
			return e.instLevel(m.val)
		}
	case kernel.LevelSucc:
		a, _ := l.Args()
		if a2 := e.instLevel(a); a2 != a {
			return kernel.LSucc(a2)
		}
	case kernel.LevelMax, kernel.LevelIMax:
		a, b := l.Args()
		a2, b2 := e.instLevel(a), e.instLevel(b)
		if a2 != a || b2 != b {
			if l.Kind() == kernel.LevelMax {
				return kernel.LMax(a2, b2)
			}
			return kernel.LIMax(a2, b2)
		}
	}
	return l
}

// mapExpr rebuilds t bottom-up. f replaces a subterm when it returns
// non-nil, and lf maps the levels of sorts and constants. Subterms
// without free variables or level parameters are left alone.
func mapExpr(t *kernel.Expr, cache map[*kernel.Expr]*kernel.Expr, f func(*kernel.Expr) *kernel.Expr, lf func(*kernel.Level) *kernel.Level) *kernel.Expr {
	if !t.HasFVar() && (lf == nil || !t.HasLevelParam()) {
		return t
	}
	if r, ok := cache[t]; ok {
		return r
	}
	r := f(t)
	if r == nil {
		r = t
		rec := func(x *kernel.Expr) *kernel.Expr { return mapExpr(x, cache, f, lf) }
		switch t.Kind() {
		case kernel.KSort:
			if lf != nil {
				if l := lf(t.SortLevel()); l != t.SortLevel() {
					r = kernel.Sort(l)
				}
			}
		case kernel.KConst:
			if lf != nil {
				ls := t.Levels()
				changed := false
				for i, l := range ls {
					if l2 := lf(l); l2 != l {
						ls[i], changed = l2, true
					}
				}
				if changed {
					r = kernel.Const(t.ConstName(), ls...)
				}
			}
		case kernel.KApp:
			fn, arg := rec(t.Fn()), rec(t.Arg())
			if fn != t.Fn() || arg != t.Arg() {
				r = kernel.App(fn, arg)
			}
		case kernel.KLam, kernel.KPi:
			ty, body := rec(t.Type()), rec(t.Body())
			if ty != t.Type() || body != t.Body() {
				if t.Kind() == kernel.KLam {
					r = kernel.Lam(t.Name(), t.Info(), ty, body)
				} else {
					r = kernel.Pi(t.Name(), t.Info(), ty, body)
				}
			}
		case kernel.KLet:
			ty, val, body := rec(t.Type()), rec(t.Value()), rec(t.Body())
			if ty != t.Type() || val != t.Value() || body != t.Body() {
				r = kernel.Let(t.Name(), ty, val, body)
			}
		case kernel.KProj:
			if arg := rec(t.Arg()); arg != t.Arg() {
				r = kernel.Proj(t.ConstName(), t.Index(), arg)
			}
		}
	}
	cache[t] = r
	return r
}

// forEachExpr calls f on t and its subterms, until f returns false for a
// subterm, which is then not entered.
func forEachExpr(t *kernel.Expr, f func(*kernel.Expr) bool) {
	if !f(t) {
		return
	}
	switch t.Kind() {
	case kernel.KApp:
		forEachExpr(t.Fn(), f)
		forEachExpr(t.Arg(), f)
	case kernel.KLam, kernel.KPi:
		forEachExpr(t.Type(), f)
		forEachExpr(t.Body(), f)
	case kernel.KLet:
		forEachExpr(t.Type(), f)
		forEachExpr(t.Value(), f)
		forEachExpr(t.Body(), f)
	case kernel.KProj:
		forEachExpr(t.Arg(), f)
	}
}

// forEachLevel calls f on the levels of the sorts and constants of t.
func forEachLevel(t *kernel.Expr, f func(*kernel.Level)) {
	forEachExpr(t, func(x *kernel.Expr) bool {
		if !x.HasLevelParam() {
			return false
		}
		switch x.Kind() {
		case kernel.KSort:
			f(x.SortLevel())
		case kernel.KConst:
			for _, l := range x.Levels() {
				f(l)
			}
		}
		return true
	})
}

// levelParams returns the level parameters of l, with duplicates.
func levelParamsOf(l *kernel.Level, out []string) []string {
	switch l.Kind() {
	case kernel.LevelParam:
		return append(out, l.ParamName())
	case kernel.LevelSucc:
		a, _ := l.Args()
		return levelParamsOf(a, out)
	case kernel.LevelMax, kernel.LevelIMax:
		a, b := l.Args()
		return levelParamsOf(b, levelParamsOf(a, out))
	}
	return out
}

// metas returns the unassigned metavariables of t, after instantiation,
// in order of first occurrence.
func (e *elab) metas(t *kernel.Expr) []*meta {
	var out []*meta
	seen := map[*meta]bool{}
	forEachExpr(e.instantiate(t), func(x *kernel.Expr) bool {
		if !x.HasFVar() {
			return false
		}
		if m := e.metaOf(x); m != nil && !seen[m] {
			seen[m] = true
			out = append(out, m)
		}
		return true
	})
	return out
}

// levelMetas returns the unassigned level metavariables of t, after
// instantiation.
func (e *elab) levelMetas(t *kernel.Expr) []*lmeta {
	var out []*lmeta
	seen := map[*lmeta]bool{}
	forEachLevel(e.instantiate(t), func(l *kernel.Level) {
		for _, p := range levelParamsOf(l, nil) {
			if m := e.mctx.lmetas[p]; m != nil && m.val == nil && !seen[m] {
				seen[m] = true
				out = append(out, m)
			}
		}
	})
	return out
}

// hasMeta reports whether t has unassigned metavariables of either kind.
func (e *elab) hasMeta(t *kernel.Expr) bool {
	return len(e.metas(t)) > 0 || len(e.levelMetas(t)) > 0
}

// piOver returns Π(xs). body, and lamOver λ(xs). body, as kernel.PiOver
// and kernel.LamOver do, after raising the metavariables that may depend
// on xs, and instantiating.
func (e *elab) piOver(xs []*kernel.Expr, body *kernel.Expr) *kernel.Expr {
	xs, body = e.prepare(xs, body)
	return kernel.PiOver(xs, body)
}

func (e *elab) lamOver(xs []*kernel.Expr, body *kernel.Expr) *kernel.Expr {
	xs, body = e.prepare(xs, body)
	return kernel.LamOver(xs, body)
}

// abstract is kernel.Abstract after raising, for locals without values.
func (e *elab) abstract(t *kernel.Expr, xs ...*kernel.Expr) *kernel.Expr {
	xs, t = e.prepare(xs, t)
	return kernel.Abstract(t, xs...)
}

// prepare readies body for abstracting xs. An unassigned metavariable ?m
// whose context contains some of xs could later be assigned a term that
// mentions them, which abstraction must see. So ?m is raised: it is
// assigned ?n(ys), where ys are the locals of its context from the first
// of xs on, and ?n is a fresh metavariable of a function type. Then
// everything is instantiated. The types of xs may have changed, so xs
// are replaced by fresh locals where needed.
func (e *elab) prepare(xs []*kernel.Expr, body *kernel.Expr) ([]*kernel.Expr, *kernel.Expr) {
	if len(e.mctx.metas) == 0 || len(xs) == 0 {
		return xs, e.instantiate(body)
	}
	in := map[uint64]bool{}
	for _, x := range xs {
		in[x.ID()] = true
	}
	ts := []*kernel.Expr{body}
	for _, x := range xs {
		ts = append(ts, x.Type())
		if x.Value() != nil {
			ts = append(ts, x.Value())
		}
	}
	for _, t := range ts {
		for _, m := range e.metas(t) {
			e.raiseMeta(m, in)
		}
	}
	var olds, news []*kernel.Expr
	subst := func(t *kernel.Expr) *kernel.Expr {
		t = e.instantiate(t)
		if len(olds) == 0 {
			return t
		}
		return kernel.Instantiate(kernel.Abstract(t, olds...), news...)
	}
	ys := make([]*kernel.Expr, len(xs))
	for i, x := range xs {
		ty := subst(x.Type())
		var val *kernel.Expr
		if x.Value() != nil {
			val = subst(x.Value())
		}
		if ty == x.Type() && val == x.Value() {
			ys[i] = x
			continue
		}
		if val != nil {
			ys[i] = kernel.NewLetFVar(x.Name(), ty, val)
		} else {
			ys[i] = kernel.NewLocal(x.Name(), x.Info(), ty)
		}
		olds, news = append(olds, x), append(news, ys[i])
	}
	return ys, subst(body)
}

// raiseMeta raises m over the locals of in, if its context has any.
// Let-bound locals are replaced by their values instead.
func (e *elab) raiseMeta(m *meta, in map[uint64]bool) {
	if m.goal || m.dbody != nil {
		return // a goal is assigned by delayed abstraction
	}
	k := -1
	for i, y := range m.ctx {
		if in[y.ID()] {
			k = i
			break
		}
	}
	if k < 0 {
		return
	}
	ys := m.ctx[k:]
	var olds, news []*kernel.Expr // substitution, old fvar → new term
	var params, args []*kernel.Expr
	subst := func(t *kernel.Expr) *kernel.Expr {
		if len(olds) == 0 {
			return t
		}
		return kernel.Instantiate(kernel.Abstract(t, olds...), news...)
	}
	for _, y := range ys {
		ty := subst(e.instantiate(y.Type()))
		if v := y.Value(); v != nil {
			olds, news = append(olds, y), append(news, subst(e.instantiate(v)))
			continue
		}
		p := kernel.NewLocal(y.Name(), kernel.BDefault, ty)
		olds, news = append(olds, y), append(news, p)
		params, args = append(params, p), append(args, y)
	}
	ty := e.piOver(params, subst(e.instantiate(m.fvar.Type())))
	ctx := m.ctx[:k:k]
	n := e.addMeta(ty, ctx, m.pos, m.fvar.Name()[1:], m.what)
	e.assign(m, kernel.App(n, args...))
}

// refresh prepares t for the kernel. Free variables keep the types they
// were created with, which may have metavariables assigned since: the
// kernel would not see the assignments. So t is instantiated, and such
// variables are replaced by copies with instantiated types. It returns
// the copies and the variables they replace, to map results back.
func (e *elab) refresh(ts ...*kernel.Expr) (rs, olds, news []*kernel.Expr) {
	rs = make([]*kernel.Expr, len(ts))
	any := false
	for i, t := range ts {
		rs[i] = e.instantiate(t)
		any = any || rs[i].HasFVar()
	}
	if e.mctx.assigned == 0 || !any {
		return rs, nil, nil
	}
	done := map[uint64]*kernel.Expr{}
	cache := map[*kernel.Expr]*kernel.Expr{}
	var fix func(t *kernel.Expr) *kernel.Expr
	fixVar := func(x *kernel.Expr) *kernel.Expr {
		if y, ok := done[x.ID()]; ok {
			return y
		}
		done[x.ID()] = x
		ty := fix(e.instantiate(x.Type()))
		var val *kernel.Expr
		if x.Value() != nil {
			val = fix(e.instantiate(x.Value()))
		}
		if ty == x.Type() && val == x.Value() {
			return x
		}
		var y *kernel.Expr
		if val != nil {
			y = kernel.NewLetFVar(x.Name(), ty, val)
		} else {
			y = kernel.NewLocal(x.Name(), x.Info(), ty)
		}
		done[x.ID()] = y
		olds, news = append(olds, x), append(news, y)
		return y
	}
	fix = func(t *kernel.Expr) *kernel.Expr {
		return mapExpr(t, cache, func(x *kernel.Expr) *kernel.Expr {
			if x.Kind() == kernel.KFVar {
				if y := fixVar(x); y != x {
					return y
				}
			}
			return nil
		}, nil)
	}
	for i, t := range rs {
		rs[i] = fix(t)
	}
	return rs, olds, news
}

// unrefresh maps a result of the kernel back to the original variables.
func unrefresh(r *kernel.Expr, olds, news []*kernel.Expr) *kernel.Expr {
	if len(news) == 0 {
		return r
	}
	return kernel.Instantiate(kernel.Abstract(r, news...), olds...)
}
