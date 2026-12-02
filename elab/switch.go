package elab

import (
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// Switch compilation (spec §5.11), after Lean's match compiler. Each
// alternative's patterns are elaborated first, into terms over fresh
// pattern locals, and its body becomes a function of those locals. Then a
// case tree of T.CasesOn chooses the alternative for each value: it looks
// at the first row that may match, and splits the first column where that
// row has a constructor. A row whose patterns are all variables matches.

// pat is an elaborated pattern.
type pat struct {
	pos   syntax.Pos
	local *kernel.Expr // a variable: its local, or nil if the types determine it
	ctor  kernel.Name  // a constructor pattern
	args  []*pat       // its fields, implicit ones included
	// For a variable that matches a scrutinee of an inductive family whose
	// indices are variables: locals for the indices of its type.
	idx []*kernel.Expr
}

func (p *pat) isVar() bool { return p.ctor == kernel.Name{} }

// alt is an alternative: one PatternRow of a case, with its body.
type alt struct {
	pos    syntax.Pos
	pats   []*pat
	locals []*kernel.Expr // the pattern locals, in order
	fn     *kernel.Expr   // λ(locals, deps). body
	used   bool
	// The pattern variables that the types determine, as let-bound
	// locals for the body.
	aliases []*kernel.Expr
	// The scrutinees, and the indices of those of inductive families
	// whose indices are variables, are replaced by from → to in the
	// goal of the body.
	from, to []*kernel.Expr
}

// row is a row of the matrix that the case tree splits.
type row struct {
	pats     []*pat
	alt      *alt
	assigned map[*kernel.Expr]*kernel.Expr // pattern local → its value
}

// switchExpr elaborates a switch expression.
func (e *elab) switchExpr(x *syntax.Switch, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	if expected == nil {
		expected = e.freshType(x.Pos(), "the type of the switch")
	}
	goal := expected

	// The scrutinees. A local variable is matched in place, so that the
	// cases see it replaced by their patterns; another value is matched
	// through a fresh local.
	var cols, vals, fresh []*kernel.Expr
	for _, s := range x.Scrutinees {
		v, ty := e.elab(s, nil)
		v, ty = e.instantiate(v), e.instantiate(ty)
		if v.Kind() == kernel.KFVar && v.Value() == nil && e.metaOf(v) == nil {
			cols = append(cols, v)
			continue
		}
		l := kernel.NewLocal("x", kernel.BDefault, ty)
		cols, vals, fresh = append(cols, l), append(vals, v), append(fresh, l)
	}
	m := &matcher{e: e, sw: x, roots: cols}
	gen := slices.Clone(cols)
	for _, c := range cols {
		idx := m.indexVars(c)
		m.famIdx = append(m.famIdx, idx)
		gen = append(gen, nonNil(idx)...)
	}
	deps := e.dependents(gen)
	for _, cl := range x.Clauses {
		m.clause(cl, cols, deps, goal)
	}
	t := m.compile(state{cols: cols, rows: m.rows, deps: deps, goal: goal, ex: map[*kernel.Expr]example{}})
	t = headBeta(t, deps)
	for _, a := range m.alts {
		if !a.used && !m.failed {
			e.c.errorf(a.pos, "case can never match")
			e.failed = true
		}
	}
	if len(fresh) > 0 {
		t = kernel.App(e.lamOver(fresh, t), vals...)
	}
	return t, goal
}

// dependents returns the locals in scope whose types depend on the
// locals xs, directly or through other dependents. Switching on xs
// generalizes them (§5.11).
func (e *elab) dependents(xs []*kernel.Expr) []*kernel.Expr {
	ids := map[uint64]bool{}
	for _, x := range xs {
		ids[x.ID()] = true
	}
	var deps []*kernel.Expr
	seen := map[uint64]bool{}
	for _, b := range e.scope {
		x := b.fvar
		if x == nil || x.Value() != nil || ids[x.ID()] || seen[x.ID()] || e.local(b.name) != x {
			continue
		}
		if mentionsAny(e.instantiate(x.Type()), ids) {
			ids[x.ID()], seen[x.ID()] = true, true
			deps = append(deps, x)
		}
	}
	return deps
}

func mentionsAny(t *kernel.Expr, ids map[uint64]bool) bool {
	found := false
	forEachExpr(t, func(y *kernel.Expr) bool {
		if found || !y.HasFVar() {
			return false
		}
		if y.Kind() == kernel.KFVar && ids[y.ID()] {
			found = true
		}
		return true
	})
	return found
}

// replace substitutes vs for the locals xs in t, after raising the
// metavariables that may depend on them.
func (e *elab) replace(t *kernel.Expr, xs, vs []*kernel.Expr) *kernel.Expr {
	return kernel.Instantiate(e.abstract(t, xs...), vs...)
}

// matcher compiles one switch.
type matcher struct {
	e      *elab
	sw     *syntax.Switch
	alts   []*alt
	rows   []*row
	roots  []*kernel.Expr   // the columns of the scrutinees
	famIdx [][]*kernel.Expr // for each, its indices if they are variables
	failed bool             // a case failed, or a missing case was reported

	// caseBody, if set, makes the body of a clause instead of elaborating
	// it, with the pattern locals in scope: cases uses it for goals.
	caseBody func(cl syntax.SwitchClause, a *alt, exp *kernel.Expr) *kernel.Expr
}

// indexVars returns, for each index of the type of x if x is of an
// inductive family, the index if it is a local variable, distinct from the
// others and from x and not in the parameters, or nil. Matching on x
// generalizes those variables. It returns nil if there are none.
func (m *matcher) indexVars(x *kernel.Expr) []*kernel.Expr {
	e := m.e
	ii, _, args, ok := e.inductiveOf(m.sw.Pos(), e.instantiate(x.Type()))
	if !ok || ii.NumIndices == 0 {
		return nil
	}
	idx := args[ii.NumParams:]
	out := make([]*kernel.Expr, len(idx))
	any := false
	for k, i := range idx {
		if i.Kind() != kernel.KFVar || i.Value() != nil || e.metaOf(i) != nil || i == x || slices.Contains(out, i) {
			continue
		}
		if slices.ContainsFunc(args[:ii.NumParams], func(p *kernel.Expr) bool { return mentionsAny(p, map[uint64]bool{i.ID(): true}) }) {
			continue
		}
		out[k], any = i, true
	}
	if !any {
		return nil
	}
	return out
}

// nonNil returns the entries of xs that are not nil.
func nonNil(xs []*kernel.Expr) []*kernel.Expr {
	var out []*kernel.Expr
	for _, x := range xs {
		if x != nil {
			out = append(out, x)
		}
	}
	return out
}

// clause elaborates the alternatives of a case, and their bodies.
func (m *matcher) clause(cl syntax.SwitchClause, cols, deps []*kernel.Expr, goal *kernel.Expr) {
	e := m.e
	var alts []*alt
	var body *syntax.Block
	switch cl := cl.(type) {
	case *syntax.SwitchCase:
		body = cl.Body
		for _, r := range cl.Alts {
			var a *alt
			e.recovering(func() { a = m.patterns(r, cols) }, func() { m.failed = true })
			if a == nil {
				return
			}
			alts = append(alts, a)
		}
		m.sameNames(alts)
	case *syntax.SwitchDefault:
		body = cl.Body
		r := &syntax.PatternRow{}
		for range cols {
			r.Patterns = append(r.Patterns, &syntax.WildPat{Span: syntax.Span{From: cl.Pos(), To: cl.Pos()}})
		}
		var a *alt
		e.recovering(func() { a = m.patterns(r, cols) }, func() { m.failed = true })
		if a == nil {
			return
		}
		alts = append(alts, a)
	}
	// The body is elaborated once for each alternative, against the goal
	// with the scrutinees replaced by the alternative's patterns.
	for _, a := range alts {
		altDeps := make([]*kernel.Expr, len(deps))
		for i, d := range deps {
			ty := e.replace(d.Type(), append(slices.Clone(a.from), deps[:i]...), append(slices.Clone(a.to), altDeps[:i]...))
			altDeps[i] = kernel.NewLocal(d.Name(), d.Info(), ty)
		}
		exp := e.replace(goal, append(slices.Clone(a.from), deps...), append(slices.Clone(a.to), altDeps...))
		n := 0
		for _, l := range append(slices.Clone(a.locals), a.aliases...) {
			e.push(l.Name(), l)
			n++
		}
		for _, d := range altDeps {
			e.push(d.Name(), d)
			n++
		}
		var t *kernel.Expr
		e.recovering(func() {
			if m.caseBody != nil {
				t = m.caseBody(cl, a, exp)
			} else {
				t = e.block(body, exp)
			}
		}, func() {
			t = e.errorTerm(exp)
			m.failed = true
		})
		t = e.lamOver(a.aliases, t)
		e.pop(n)
		a.fn = e.lamOver(append(slices.Clone(a.locals), altDeps...), t)
		m.alts = append(m.alts, a)
		m.rows = append(m.rows, &row{pats: a.pats, alt: a, assigned: map[*kernel.Expr]*kernel.Expr{}})
	}
}

// sameNames checks that the alternatives of a case bind the same names,
// with the same types (§5.11).
func (m *matcher) sameNames(alts []*alt) {
	e := m.e
	names := func(a *alt) map[string]*kernel.Expr {
		out := map[string]*kernel.Expr{}
		for _, l := range append(slices.Clone(a.locals), a.aliases...) {
			if l.Name() != "_" {
				out[l.Name()] = l
			}
		}
		return out
	}
	first := names(alts[0])
	for _, a := range alts[1:] {
		other := names(a)
		if !maps.EqualFunc(first, other, func(x, y *kernel.Expr) bool { return true }) {
			e.c.errorf(a.pos, "alternatives must bind the same names: %s and %s", nameList(first), nameList(other))
			e.failed, m.failed = true, true
			continue
		}
		for n, x := range first {
			if !e.unify(a.pos, x.Type(), other[n].Type()) {
				e.c.errorf(a.pos, "alternatives bind %s with different types: %s and %s", n, e.str(e.instantiate(x.Type())), e.str(e.instantiate(other[n].Type())))
				e.failed, m.failed = true, true
			}
		}
	}
}

func nameList(names map[string]*kernel.Expr) string {
	if len(names) == 0 {
		return "no names"
	}
	ks := slices.Sorted(maps.Keys(names))
	return strings.Join(ks, ", ")
}

// patterns elaborates a pattern row against the scrutinees. The types of
// the patterns must agree with those of the scrutinees: unifying them
// determines the implicit fields of constructors, which are metavariables
// until then, as inaccessible patterns. Those not determined become
// pattern variables.
func (m *matcher) patterns(r *syntax.PatternRow, cols []*kernel.Expr) *alt {
	e := m.e
	pos := r.Patterns[0].Pos()
	if len(r.Patterns) != len(cols) {
		e.fail(pos, "%s for %s", plural(len(r.Patterns), "pattern"), plural(len(cols), "value"))
	}
	a := &alt{pos: pos}
	pe := &patElab{e: e, a: a, names: map[string]bool{}, cols: cols}
	for i, p := range r.Patterns {
		// Later scrutinees' types may mention earlier ones.
		ty := e.replace(e.instantiate(cols[i].Type()), a.from, a.to)
		idx := m.famIdx[i]
		if idx != nil {
			// An index that an earlier column already generalized is
			// replaced in ty: this column's pattern must agree with it.
			idx = slices.Clone(idx)
			left := false
			for k, g := range idx {
				if g != nil && slices.ContainsFunc(a.from, func(x *kernel.Expr) bool { return kernel.Equal(x, g) }) {
					idx[k] = nil
				}
				left = left || idx[k] != nil
			}
			if !left {
				idx = nil
			}
		}
		var q *pat
		var t *kernel.Expr
		if v, ok := varPattern(p); ok && idx != nil {
			// A variable matches any values of the variable indices.
			ii, f, args, _ := e.inductiveOf(p.Pos(), ty)
			ts, _ := open(instantiatePis(e.typeOfConst(f), args[:ii.NumParams]), ii.NumIndices)
			is := make([]*kernel.Expr, len(ts))
			vals := slices.Clone(args[ii.NumParams:])
			for k := range ts {
				if idx[k] != nil {
					is[k] = kernel.NewLocal("_", kernel.BDefault, replace(ts[k].Type(), ts[:k], vals[:k]))
					vals[k] = is[k]
					a.locals = append(a.locals, is[k])
					a.from, a.to = append(a.from, idx[k]), append(a.to, is[k])
				}
			}
			q, t = pe.variable(p, v, kernel.App(f, append(slices.Clone(args[:ii.NumParams]), vals...)...))
			q.idx = is
		} else {
			q, t = pe.pattern(p, ty)
			pe.agree(p, t, ty, idx)
			if idx != nil {
				_, _, args, _ := e.inductiveOf(p.Pos(), e.inferType(p.Pos(), e.instantiate(t)))
				pidx := args[len(args)-len(idx):]
				for k, g := range idx {
					if g != nil {
						a.from, a.to = append(a.from, g), append(a.to, pidx[k])
					}
				}
			}
		}
		a.pats = append(a.pats, q)
		a.from, a.to = append(a.from, cols[i]), append(a.to, t)
	}
	pe.settle()
	for i, t := range a.to {
		a.to[i] = e.instantiate(t)
	}
	return a
}

// typeOfConst returns the type of the constant f, at its levels.
func (e *elab) typeOfConst(f *kernel.Expr) *kernel.Expr {
	d, _ := e.c.env.Lookup(f.ConstName())
	return kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), f.Levels())
}

// varPattern returns the name of p if it is a variable or a wildcard.
func varPattern(p syntax.Pattern) (string, bool) {
	switch p := p.(type) {
	case *syntax.ParenPat:
		return varPattern(p.X)
	case *syntax.WildPat:
		return "_", true
	}
	return "", false
}

func plural(n int, s string) string {
	if n == 1 {
		return "1 " + s
	}
	return fmt.Sprintf("%d %ss", n, s)
}

// patElab elaborates the patterns of one alternative.
type patElab struct {
	e      *elab
	a      *alt
	cols   []*kernel.Expr // the scrutinees' columns
	names  map[string]bool
	metas  map[*kernel.Expr]*pat   // pattern variables, until settled
	names2 map[*kernel.Expr]string // and their names
}

// implicitField makes a metavariable for an implicit field of a
// constructor pattern that gives none. It holds its place among the
// pattern locals until settled.
func (pe *patElab) implicitField(p syntax.Node, name string, ty *kernel.Expr) (*pat, *kernel.Expr) {
	x := pe.e.newMeta(ty, p.Pos(), name, "the implicit field "+name)
	q := &pat{pos: p.Pos(), local: x}
	pe.hold(x, q, "_")
	return q, x
}

// agree unifies the type of the pattern term t with ty, the type of the
// scrutinee, as far as they unify without leaving constraints: argument
// by argument if they are the same inductive type. The indices that are
// variables, those of vars, are skipped: they are generalized instead.
func (pe *patElab) agree(p syntax.Node, t, ty *kernel.Expr, vars []*kernel.Expr) {
	e := pe.e
	pty := e.whnf(p.Pos(), e.inferType(p.Pos(), e.instantiate(t)))
	ty = e.whnf(p.Pos(), ty)
	try := func(a, b *kernel.Expr) {
		mk := e.mark()
		if !e.unify(p.Pos(), a, b) || len(e.mctx.postponed) > len(mk.postponed) {
			e.undo(mk)
			pe.substitute(e.instantiate(a), e.instantiate(b))
		}
	}
	// Descend into applications of the same constant: types, and the
	// constructors in their indices.
	var deep func(a, b *kernel.Expr, depth int)
	deep = func(a, b *kernel.Expr, depth int) {
		f, as := kernel.AppArgs(a)
		g, bs := kernel.AppArgs(b)
		// Offsets on Nat unify as wholes: ?m + 1 + 1 with n + 2.
		if _, _, ok := natView(a); ok {
			try(a, b)
			return
		}
		if _, _, ok := natView(b); ok {
			try(a, b)
			return
		}
		if depth < 8 && f.Kind() == kernel.KConst && g.Kind() == kernel.KConst && f.ConstName() == g.ConstName() && len(as) == len(bs) {
			for i := range as {
				deep(e.instantiate(as[i]), e.instantiate(bs[i]), depth+1)
			}
			return
		}
		// Different heads: they may compute to the same constructor.
		if depth < 8 && !sameHead(f, g) && e.metaOf(f) == nil && e.metaOf(g) == nil {
			a2, b2 := e.whnf(p.Pos(), a), e.whnf(p.Pos(), b)
			if !kernel.Equal(a2, a) || !kernel.Equal(b2, b) {
				deep(a2, b2, depth+1)
				return
			}
		}
		try(a, b)
	}
	f, as := kernel.AppArgs(pty)
	g, bs := kernel.AppArgs(ty)
	if len(vars) > 0 && f.Kind() == kernel.KConst && g.Kind() == kernel.KConst && f.ConstName() == g.ConstName() && len(as) == len(bs) {
		np := len(as) - len(vars)
		for i := range as {
			if i < np || vars[i-np] == nil {
				deep(e.instantiate(as[i]), e.instantiate(bs[i]), 1)
			}
		}
		return
	}
	deep(pty, ty, 0)
}

// substitute handles an index equation a == b between different locals,
// which the case tree solves by replacing a with b, or else b with a
// (§5.11): the body's goal sees the same replacement.
func (pe *patElab) substitute(a, b *kernel.Expr) {
	if v, t := pe.solvable(a, b); v != nil {
		pe.a.from, pe.a.to = append(pe.a.from, v), append(pe.a.to, t)
	} else if v, t := pe.solvable(b, a); v != nil {
		pe.a.from, pe.a.to = append(pe.a.from, v), append(pe.a.to, t)
	}
}

// solvable returns v and t if the equation v == t can be solved by
// replacing the local v with t, as matcher.solvable decides.
func (pe *patElab) solvable(v, t *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e := pe.e
	if v.Kind() != kernel.KFVar || v.Value() != nil || e.metaOf(v) != nil || slices.Contains(pe.cols, v) ||
		t.Kind() != kernel.KFVar || e.metaOf(t) != nil || mentionsAny(t, map[uint64]bool{v.ID(): true}) {
		return nil, nil
	}
	if !slices.ContainsFunc(e.scope, func(b binding) bool { return b.fvar == v }) {
		return nil, nil
	}
	deps := e.dependents(pe.cols)
	ids := map[uint64]bool{v.ID(): true}
	for _, b := range e.scope {
		y := b.fvar
		if y != nil && y != v && !slices.Contains(deps, y) && !slices.Contains(pe.cols, y) && mentionsAny(e.instantiate(y.Type()), ids) {
			return nil, nil
		}
	}
	return v, t
}

// settle turns the pattern variables and implicit fields that
// unification did not determine into pattern locals. A determined pattern
// variable becomes an alias of its value.
func (pe *patElab) settle() {
	e := pe.e
	var locals []*kernel.Expr
	for _, x := range pe.a.locals {
		q, ok := pe.metas[x]
		if !ok {
			locals = append(locals, x)
			continue
		}
		name := pe.names2[x]
		if m := e.metaOf(x); m.val != nil {
			q.local = nil
			if name != "_" {
				pe.a.aliases = append(pe.a.aliases, kernel.NewLetFVar(name, e.instantiate(x.Type()), e.instantiate(x)))
			}
			continue
		}
		l := kernel.NewLocal(name, kernel.BDefault, e.instantiate(x.Type()))
		e.assign(e.metaOf(x), l)
		q.local = l
		locals = append(locals, l)
	}
	pe.a.locals = locals
}

// variable makes a pattern variable named name, of type ty.
func (pe *patElab) variable(id syntax.Node, name string, ty *kernel.Expr) (*pat, *kernel.Expr) {
	if name != "_" {
		if pe.names[name] {
			pe.e.fail(id.Pos(), "%s is bound twice in the pattern", name)
		}
		pe.names[name] = true
	}
	// A metavariable until settled: the types may determine it.
	x := pe.e.newMeta(ty, id.Pos(), name, "the pattern variable "+name)
	q := &pat{pos: id.Pos(), local: x}
	pe.hold(x, q, name)
	return q, x
}

// hold records a metavariable that stands for a pattern variable named
// name until settled, in its place among the pattern locals.
func (pe *patElab) hold(x *kernel.Expr, q *pat, name string) {
	if pe.metas == nil {
		pe.metas = map[*kernel.Expr]*pat{}
		pe.names2 = map[*kernel.Expr]string{}
	}
	pe.metas[x] = q
	pe.names2[x] = name
	pe.a.locals = append(pe.a.locals, x)
}

// pattern elaborates p, a pattern of type ty. It returns it with its
// value as a term over the pattern locals.
func (pe *patElab) pattern(p syntax.Pattern, ty *kernel.Expr) (*pat, *kernel.Expr) {
	e := pe.e
	switch p := p.(type) {
	case *syntax.ParenPat:
		return pe.pattern(p.X, ty)
	case *syntax.WildPat:
		return pe.variable(p, "_", ty)
	case *syntax.NamePat:
		if c := pe.ctorNamed(p, ty); c != nil {
			return pe.ctor(p, c, ty, p.Implicit, p.Args)
		}
		if len(p.Name.Parts) == 1 && p.Implicit == nil && p.Args == nil {
			return pe.variable(p, p.Name.Parts[0].Name, ty)
		}
		e.fail(p.Pos(), "%s is not a constructor of %s", pathString(p.Name), e.str(ty))
	case *syntax.AnonPat:
		if ii, f, _, ok := e.inductiveOf(p.Pos(), ty); ok && e.isList(f) {
			return pe.listPat(p, ty, ii.Ctors[0], ii.Ctors[1])
		}
		ct := pe.structCtor(p, ty)
		return pe.ctor(p, ct, ty, nil, p.Elems)
	case *syntax.IntPat:
		pe.literal(p, ty, "Nat")
		pe.small(p, p.Value)
		return natPat(p.Pos(), p.Value, nil), kernel.NatLit(p.Value)
	case *syntax.AddPat:
		pe.literal(p, ty, "Nat")
		pe.small(p, p.Offset)
		q, t := pe.pattern(p.Base, ty)
		return natPat(p.Pos(), p.Offset, q), kernel.App(preludeConst("Nat.Add"), t, kernel.NatLit(p.Offset))
	case *syntax.CharPat:
		pe.literal(p, ty, "Char")
		return charPat(p.Pos(), p.Value), kernel.App(preludeConst("Char.OfNat"), kernel.NatLitU(uint64(p.Value)))
	case *syntax.StringPat:
		pe.literal(p, ty, "String")
		list := &pat{pos: p.Pos(), ctor: kernel.MkName(preludePath, "List", "Nil")}
		rs := []rune(p.Value)
		for i := len(rs) - 1; i >= 0; i-- {
			list = &pat{pos: p.Pos(), ctor: kernel.MkName(preludePath, "List", "Cons"), args: []*pat{charPat(p.Pos(), rs[i]), list}}
		}
		q := &pat{pos: p.Pos(), ctor: kernel.MkName(preludePath, "String", "Mk"), args: []*pat{list}}
		return q, kernel.StrLit(p.Value)
	}
	panic("unknown pattern")
}

// listPat elaborates {p1, …, pn} against a list, whose constructors are
// nilName and consName: Cons(p1, {p2, …, pn}), or Nil for {}.
func (pe *patElab) listPat(p *syntax.AnonPat, ty *kernel.Expr, nilName, consName kernel.Name) (*pat, *kernel.Expr) {
	if len(p.Elems) == 0 {
		return pe.ctor(p, &nilName, ty, nil, nil)
	}
	rest := &syntax.AnonPat{Span: syntax.Span{From: p.End() - 1, To: p.End()}}
	if len(p.Elems) > 1 {
		rest = &syntax.AnonPat{Span: syntax.Span{From: p.Elems[1].Pos(), To: p.End()}, Elems: p.Elems[1:]}
	}
	return pe.ctor(p, &consName, ty, nil, []syntax.Pattern{p.Elems[0], rest})
}

// literal checks that a literal pattern p is of the prelude type name.
func (pe *patElab) literal(p syntax.Pattern, ty *kernel.Expr, name string) {
	f, _ := kernel.AppArgs(pe.e.whnf(p.Pos(), ty))
	if f.Kind() != kernel.KConst || f.ConstName() != kernel.MkName(preludePath, name) {
		pe.e.fail(p.Pos(), "%s pattern for a value of type %s", strings.ToLower(name), pe.e.str(ty))
	}
}

// small checks that a literal in a pattern is small enough: it becomes a
// chain of successors.
func (pe *patElab) small(p syntax.Pattern, n *big.Int) {
	if !n.IsInt64() || n.Int64() > maxLiteralPattern {
		pe.e.fail(p.Pos(), "literal pattern %v is too large: the limit is %d", n, maxLiteralPattern)
	}
}

// natPat returns the pattern base + n, as n successors of base, or of
// Zero if base is nil.
func natPat(pos syntax.Pos, n *big.Int, base *pat) *pat {
	q := base
	if q == nil {
		q = &pat{pos: pos, ctor: kernel.MkName(preludePath, "Nat", "Zero")}
	}
	for range n.Int64() {
		q = &pat{pos: pos, ctor: kernel.MkName(preludePath, "Nat", "Succ"), args: []*pat{q}}
	}
	return q
}

const maxLiteralPattern = 1 << 16

func charPat(pos syntax.Pos, r rune) *pat {
	return &pat{pos: pos, ctor: kernel.MkName(preludePath, "Char", "OfNat"), args: []*pat{natPat(pos, big.NewInt(int64(r)), nil)}}
}

func pathString(p *syntax.Path) string {
	var parts []string
	for _, id := range p.Parts {
		parts = append(parts, id.Name)
	}
	return strings.Join(parts, ".")
}

// inductiveOf returns the inductive type that ty is an instance of, with
// its level arguments and arguments.
func (e *elab) inductiveOf(pos syntax.Pos, ty *kernel.Expr) (kernel.InductiveInfo, *kernel.Expr, []*kernel.Expr, bool) {
	f, args := kernel.AppArgs(e.whnf(pos, ty))
	if f.Kind() != kernel.KConst {
		return kernel.InductiveInfo{}, nil, nil, false
	}
	d, ok := e.c.env.Lookup(f.ConstName())
	if !ok {
		return kernel.InductiveInfo{}, nil, nil, false
	}
	ii, ok := d.Inductive()
	return ii, f, args, ok
}

// ctorNamed returns the constructor of ty that the pattern name p names,
// or nil if it names none. An unqualified name that is no constructor of
// ty is a variable; a qualified one must be a constructor of ty.
func (pe *patElab) ctorNamed(p *syntax.NamePat, ty *kernel.Expr) *kernel.Name {
	e := pe.e
	ii, _, _, ok := e.inductiveOf(p.Pos(), ty)
	if len(p.Name.Parts) == 1 {
		name := p.Name.Parts[0].Name
		if ok {
			for _, c := range ii.Ctors {
				if c.Last() == name {
					return &c
				}
			}
		}
		return nil
	}
	obj := e.c.lookup(p.Name.Parts[0].Name)
	if t := e.c.typeObject(p.Name.Parts[0].Name); t != nil {
		obj = t
	}
	for _, id := range p.Name.Parts[1:] {
		if obj == nil {
			break
		}
		obj = obj.Members[id.Name]
	}
	if obj == nil || obj.Kind != ObjCtor {
		e.fail(p.Pos(), "%s is not a constructor", pathString(p.Name))
	}
	if !ok || !slices.Contains(ii.Ctors, obj.KName) {
		e.fail(p.Pos(), "%s is a constructor of another type: the value is of type %s", pathString(p.Name), e.str(ty))
	}
	return &obj.KName
}

// structCtor returns the constructor of ty for an anonymous pattern: ty
// must have one constructor.
func (pe *patElab) structCtor(p syntax.Node, ty *kernel.Expr) *kernel.Name {
	ii, _, _, ok := pe.e.inductiveOf(p.Pos(), ty)
	if !ok || len(ii.Ctors) != 1 {
		pe.e.fail(p.Pos(), "cannot take apart a value of type %s with {…}: it is not a single-constructor type", pe.e.str(ty))
	}
	return &ii.Ctors[0]
}

// ctor elaborates a constructor pattern c[implicit](args) of type ty.
// An anonymous pattern {…} has no implicit part, and its last pattern
// takes the remaining fields, as an anonymous constructor does (§5.9).
func (pe *patElab) ctor(p syntax.Pattern, c *kernel.Name, ty *kernel.Expr, implicit []*syntax.PatternArg, args []syntax.Pattern) (*pat, *kernel.Expr) {
	e := pe.e
	ii, f, targs, _ := e.inductiveOf(p.Pos(), ty)
	d, _ := e.c.env.Lookup(*c)
	ct := kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), f.Levels())
	params := targs[:ii.NumParams]
	ct = instantiatePis(ct, params)
	var explicit int
	for t := ct; t.Kind() == kernel.KPi; t = t.Body() {
		if t.Info() == kernel.BDefault {
			explicit++
		}
	}
	_, anon := p.(*syntax.AnonPat)
	if anon && len(args) > explicit && explicit > 0 {
		rest := &syntax.AnonPat{Span: syntax.Span{From: args[explicit-1].Pos(), To: args[len(args)-1].End()}, Elems: args[explicit-1:]}
		args = append(slices.Clone(args[:explicit-1]), rest)
	}
	if len(args) != explicit {
		e.fail(p.Pos(), "%s has %s, but the pattern gives %d", c.Last(), plural(explicit, "field"), len(args))
	}
	byKey := map[string]syntax.Pattern{}
	var positional []syntax.Pattern
	for _, a := range implicit {
		if a.Key != nil {
			byKey[a.Key.Name] = a.Pattern
		} else {
			positional = append(positional, a.Pattern)
		}
	}
	q := &pat{pos: p.Pos(), ctor: *c}
	var fields []*kernel.Expr
	for t := ct; t.Kind() == kernel.KPi; {
		var sub syntax.Pattern
		if t.Info() == kernel.BDefault {
			sub, args = args[0], args[1:]
		} else if s, ok := byKey[t.Name()]; ok {
			sub = s
			delete(byKey, t.Name())
		} else if len(positional) > 0 {
			sub, positional = positional[0], positional[1:]
		}
		var fp *pat
		var ft *kernel.Expr
		// A parameter that is a function, as Exists's, leaves a redex.
		fty := betaHead(t.Type())
		if sub == nil {
			fp, ft = pe.implicitField(p, t.Name(), fty)
		} else {
			fp, ft = pe.pattern(sub, fty)
			if !fp.isVar() {
				// A nested constructor determines the field's indices.
				pe.agree(sub, ft, fty, nil)
			}
		}
		q.args = append(q.args, fp)
		fields = append(fields, ft)
		t = kernel.Instantiate(t.Body(), ft)
	}
	for k := range byKey {
		e.fail(p.Pos(), "%s has no implicit field %s", c.Last(), k)
	}
	if len(positional) > 0 {
		e.fail(p.Pos(), "too many implicit fields for %s", c.Last())
	}
	return q, kernel.App(kernel.Const(*c, f.Levels()...), append(slices.Clone(params), fields...)...)
}
