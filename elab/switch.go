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
		gen = append(gen, idx...)
	}
	deps := e.dependents(gen)
	for _, cl := range x.Clauses {
		m.clause(cl, cols, deps, goal)
	}
	t := m.compile(state{cols: cols, rows: m.rows, deps: deps, goal: goal, ex: map[*kernel.Expr]example{}})
	if len(deps) > 0 {
		t = kernel.App(t, deps...)
	}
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
}

// indexVars returns the indices of the type of x if x is of an inductive
// family whose indices are distinct local variables, not in its
// parameters. Matching on x then generalizes them.
func (m *matcher) indexVars(x *kernel.Expr) []*kernel.Expr {
	e := m.e
	ii, _, args, ok := e.inductiveOf(m.sw.Pos(), e.instantiate(x.Type()))
	if !ok || ii.NumIndices == 0 {
		return nil
	}
	idx := args[ii.NumParams:]
	ids := map[uint64]bool{}
	for _, i := range idx {
		if i.Kind() != kernel.KFVar || i.Value() != nil || e.metaOf(i) != nil || ids[i.ID()] || i == x {
			return nil
		}
		ids[i.ID()] = true
	}
	for _, p := range args[:ii.NumParams] {
		if mentionsAny(p, ids) {
			return nil
		}
	}
	return idx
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
		for _, l := range a.locals {
			e.push(l.Name(), l)
			n++
		}
		for _, d := range altDeps {
			e.push(d.Name(), d)
			n++
		}
		var t *kernel.Expr
		e.recovering(func() { t = e.block(body, exp) }, func() {
			t = e.errorTerm(exp)
			m.failed = true
		})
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
		for _, l := range a.locals {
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
	pe := &patElab{e: e, a: a, names: map[string]bool{}}
	for i, p := range r.Patterns {
		// Later scrutinees' types may mention earlier ones.
		ty := e.replace(e.instantiate(cols[i].Type()), a.from, a.to)
		idx := m.famIdx[i]
		var q *pat
		var t *kernel.Expr
		if v, ok := varPattern(p); ok && idx != nil {
			// A variable matches any indices.
			ii, f, args, _ := e.inductiveOf(p.Pos(), ty)
			ts, _ := open(instantiatePis(e.typeOfConst(f), args[:ii.NumParams]), ii.NumIndices)
			is := fresh(ts, kernel.BDefault)
			for k := range is {
				is[k] = kernel.NewLocal("_", kernel.BDefault, is[k].Type())
			}
			a.locals = append(a.locals, is...)
			q, t = pe.variable(p, v, kernel.App(f, append(slices.Clone(args[:ii.NumParams]), is...)...))
			q.idx = is
			a.from, a.to = append(a.from, idx...), append(a.to, is...)
		} else {
			q, t = pe.pattern(p, ty)
			pe.agree(p, t, ty)
			if idx != nil {
				_, _, args, _ := e.inductiveOf(p.Pos(), e.inferType(p.Pos(), e.instantiate(t)))
				a.from, a.to = append(a.from, idx...), append(a.to, args[len(args)-len(idx):]...)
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
	e     *elab
	a     *alt
	names map[string]bool
	metas map[*kernel.Expr]*pat // implicit fields, until settled
}

// implicitField makes a metavariable for an implicit field of a
// constructor pattern that gives none. It holds its place among the
// pattern locals until settled.
func (pe *patElab) implicitField(p syntax.Node, name string, ty *kernel.Expr) (*pat, *kernel.Expr) {
	x := pe.e.newMeta(ty, p.Pos(), name, "the implicit field "+name)
	q := &pat{pos: p.Pos(), local: x}
	if pe.metas == nil {
		pe.metas = map[*kernel.Expr]*pat{}
	}
	pe.metas[x] = q
	pe.a.locals = append(pe.a.locals, x)
	return q, x
}

// agree unifies the type of the pattern term t with ty, the type of the
// scrutinee, if they unify without leaving constraints.
func (pe *patElab) agree(p syntax.Node, t, ty *kernel.Expr) {
	e := pe.e
	pty := e.inferType(p.Pos(), e.instantiate(t))
	mk := e.mark()
	if !e.unify(p.Pos(), pty, ty) || len(e.mctx.postponed) > mk.postponed {
		e.undo(mk)
	}
}

// settle turns the implicit fields that unification did not determine
// into pattern variables, and drops the others.
func (pe *patElab) settle() {
	e := pe.e
	var locals []*kernel.Expr
	for _, x := range pe.a.locals {
		q, ok := pe.metas[x]
		if !ok {
			locals = append(locals, x)
			continue
		}
		if m := e.metaOf(x); m.val != nil {
			q.local = nil
			continue
		}
		l := kernel.NewLocal("_", kernel.BDefault, e.instantiate(x.Type()))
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
	l := kernel.NewLocal(name, kernel.BDefault, ty)
	pe.a.locals = append(pe.a.locals, l)
	return &pat{pos: id.Pos(), local: l}, l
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
		if sub == nil {
			fp, ft = pe.implicitField(p, t.Name(), t.Type())
		} else {
			fp, ft = pe.pattern(sub, t.Type())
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

