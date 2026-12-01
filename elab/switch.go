package elab

import (
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strconv"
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
	local *kernel.Expr // a variable: its local, or nil for a wildcard the compiler made
	ctor  kernel.Name  // a constructor pattern
	args  []*pat       // its fields, implicit ones included
}

func (p *pat) isVar() bool { return p.ctor == kernel.Name{} }

// alt is an alternative: one PatternRow of a case, with its body.
type alt struct {
	pos    syntax.Pos
	pats   []*pat
	locals []*kernel.Expr // the pattern locals, in order
	terms  []*kernel.Expr // the patterns as terms, one per scrutinee
	fn     *kernel.Expr   // λ(locals, deps). body
	used   bool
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
	deps := e.dependents(cols)

	m := &matcher{e: e, sw: x, roots: cols}
	for _, cl := range x.Clauses {
		m.clause(cl, cols, deps, goal)
	}
	t := m.compile(cols, m.rows, deps, goal, map[*kernel.Expr]example{})
	if len(deps) > 0 {
		t = kernel.App(t, deps...)
	}
	for _, a := range m.alts {
		if !a.used && !m.failed {
			e.c.errorf(a.pos, "case can never match: the cases before it cover its values")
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
	roots  []*kernel.Expr // the columns of the scrutinees
	failed bool           // a case failed, or a missing case was reported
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
		a := &alt{pos: cl.Pos(), terms: cols}
		for range cols {
			a.pats = append(a.pats, &pat{pos: cl.Pos()})
		}
		alts = append(alts, a)
	}
	// The body is elaborated once for each alternative, against the goal
	// with the scrutinees replaced by the alternative's patterns.
	for _, a := range alts {
		altDeps := make([]*kernel.Expr, len(deps))
		for i, d := range deps {
			ty := e.replace(d.Type(), append(slices.Clone(cols), deps[:i]...), append(slices.Clone(a.terms), altDeps[:i]...))
			altDeps[i] = kernel.NewLocal(d.Name(), d.Info(), ty)
		}
		exp := e.replace(goal, append(slices.Clone(cols), deps...), append(slices.Clone(a.terms), altDeps...))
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

// patterns elaborates a pattern row against the scrutinees.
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
		ty := e.replace(e.instantiate(cols[i].Type()), cols[:i], a.terms)
		q, t := pe.pattern(p, ty)
		a.pats = append(a.pats, q)
		a.terms = append(a.terms, t)
	}
	return a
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
		pe.e.fail(p.Pos(), "{…} pattern for %s, which is not a single-constructor type", pe.e.str(ty))
	}
	return &ii.Ctors[0]
}

// ctor elaborates a constructor pattern c[implicit](args) of type ty.
// An anonymous pattern {…} has no implicit part, and its last pattern
// takes the remaining fields, as an anonymous constructor does (§5.9).
func (pe *patElab) ctor(p syntax.Pattern, c *kernel.Name, ty *kernel.Expr, implicit []*syntax.PatternArg, args []syntax.Pattern) (*pat, *kernel.Expr) {
	e := pe.e
	ii, f, targs, _ := e.inductiveOf(p.Pos(), ty)
	if ii.NumIndices > 0 {
		e.fail(p.Pos(), "switch on an inductive family is not supported yet")
	}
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
			fp, ft = pe.variable(p, "_", t.Type())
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

// example describes a value that a case tree path stands for: a local
// split into a constructor with fields.
type example struct {
	ctor   kernel.Name
	fields []*kernel.Expr // the explicit ones
}

func renderExample(x *kernel.Expr, ex map[*kernel.Expr]example) string {
	c, ok := ex[x]
	if !ok {
		return "_"
	}
	switch c.ctor {
	case kernel.MkName(preludePath, "Char", "OfNat"):
		if r, ok := exampleChar(c, ex); ok {
			return strconv.QuoteRune(r)
		}
		return "_"
	case kernel.MkName(preludePath, "String", "Mk"):
		var b strings.Builder
		l, ok := ex[c.fields[0]]
		for ok && l.ctor == kernel.MkName(preludePath, "List", "Cons") {
			ch, ok2 := ex[l.fields[0]]
			r, ok3 := exampleChar(ch, ex)
			if !ok2 || !ok3 {
				return "_"
			}
			b.WriteRune(r)
			l, ok = ex[l.fields[1]]
		}
		if !ok {
			return "_"
		}
		return strconv.Quote(b.String())
	}
	// Natural numbers as n or _ + n.
	succ := kernel.MkName(preludePath, "Nat", "Succ")
	if c.ctor == succ || c.ctor == kernel.MkName(preludePath, "Nat", "Zero") {
		n := 0
		for ok && c.ctor == succ {
			n++
			x = c.fields[0]
			c, ok = ex[x]
		}
		switch {
		case ok:
			return fmt.Sprint(n)
		case n == 0:
			return "_"
		}
		return fmt.Sprintf("_ + %d", n)
	}
	if len(c.fields) == 0 {
		return c.ctor.Last()
	}
	var args []string
	for _, f := range c.fields {
		args = append(args, renderExample(f, ex))
	}
	return c.ctor.Last() + "(" + strings.Join(args, ", ") + ")"
}

// exampleChar returns the character that c, Char.OfNat(n), stands for,
// if n is known.
func exampleChar(c example, ex map[*kernel.Expr]example) (rune, bool) {
	if c.ctor != kernel.MkName(preludePath, "Char", "OfNat") {
		return 0, false
	}
	n, x := 0, c.fields[0]
	for {
		d, found := ex[x]
		if !found {
			return 0, false
		}
		if d.ctor == kernel.MkName(preludePath, "Nat", "Zero") {
			return rune(n), true
		}
		n++
		x = d.fields[0]
	}
}

// compile builds the case tree for rows, whose patterns match the locals
// cols, under the generalized locals deps, at type goal.
func (m *matcher) compile(cols []*kernel.Expr, rows []*row, deps []*kernel.Expr, goal *kernel.Expr, ex map[*kernel.Expr]example) *kernel.Expr {
	e := m.e
	if len(rows) == 0 {
		if !m.failed {
			var parts []string
			for _, x := range m.roots {
				parts = append(parts, renderExample(x, ex))
			}
			e.c.errorf(m.sw.Pos(), "missing case %s", strings.Join(parts, ", "))
			e.failed, m.failed = true, true
		}
		return kernel.LamOver(deps, e.errorTerm(goal))
	}
	r := rows[0]
	j := slices.IndexFunc(r.pats, func(p *pat) bool { return !p.isVar() })
	if j < 0 {
		// The first row matches.
		r.alt.used = true
		for i, p := range r.pats {
			if p.local != nil {
				r.assigned[p.local] = cols[i]
			}
		}
		var args []*kernel.Expr
		for _, l := range r.alt.locals {
			args = append(args, r.assigned[l])
		}
		return kernel.LamOver(deps, headBeta(r.alt.fn, append(args, deps...)))
	}
	return m.split(j, cols, rows, deps, goal, ex)
}

// split splits column j by the constructors of its type.
func (m *matcher) split(j int, cols []*kernel.Expr, rows []*row, deps []*kernel.Expr, goal *kernel.Expr, ex map[*kernel.Expr]example) *kernel.Expr {
	e := m.e
	pos := rows[0].pats[j].pos
	x := cols[j]
	ii, f, targs, ok := e.inductiveOf(pos, e.instantiate(x.Type()))
	if !ok {
		e.fail(pos, "cannot switch on a value of type %s: it is not an inductive type", e.str(e.instantiate(x.Type())))
	}
	params := targs[:ii.NumParams]
	motiveBody := e.piOver(deps, goal)
	level := e.sortLevel(m.sw, motiveBody, e.inferType(pos, motiveBody))
	casesName := f.ConstName().Append("CasesOn")
	cd, ok := e.c.env.Lookup(casesName)
	if !ok {
		e.fail(pos, "%s is not declared", casesName.Last())
	}
	ls := f.Levels()
	if len(cd.LevelParams()) > len(ls) {
		ls = append([]*kernel.Level{level}, ls...)
	} else if !kernel.LevelEquiv(e.instLevel(level), kernel.LZero()) {
		e.fail(pos, "cannot switch on a proof of %s to produce a value of type %s: a proof of a proposition (Prop) can only produce proofs (§8.4)",
			e.str(e.instantiate(x.Type())), e.str(e.instantiate(goal)))
	}
	motive := e.lamOver([]*kernel.Expr{x}, motiveBody)
	var minors []*kernel.Expr
	for _, c := range ii.Ctors {
		d, _ := e.c.env.Lookup(c)
		ct := instantiatePis(kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), f.Levels()), params)
		fields, _ := open(ct, -1)
		ctorApp := kernel.App(kernel.Const(c, f.Levels()...), append(slices.Clone(params), fields...)...)

		var sub []*row
		for _, r := range rows {
			p := r.pats[j]
			var args []*pat
			switch {
			case p.isVar():
				for range fields {
					args = append(args, &pat{pos: p.pos})
				}
			case p.ctor == c:
				args = p.args
			default:
				continue
			}
			nr := &row{alt: r.alt, assigned: map[*kernel.Expr]*kernel.Expr{}}
			for l, v := range r.assigned {
				nr.assigned[l] = kernel.Instantiate(kernel.Abstract(v, x), ctorApp)
			}
			if p.isVar() && p.local != nil {
				nr.assigned[p.local] = ctorApp
			}
			nr.pats = append(append(slices.Clone(r.pats[:j]), args...), r.pats[j+1:]...)
			sub = append(sub, nr)
		}
		newDeps := make([]*kernel.Expr, len(deps))
		for i, d := range deps {
			ty := e.replace(d.Type(), append([]*kernel.Expr{x}, deps[:i]...), append([]*kernel.Expr{ctorApp}, newDeps[:i]...))
			newDeps[i] = kernel.NewLocal(d.Name(), d.Info(), ty)
		}
		g := e.replace(goal, append([]*kernel.Expr{x}, deps...), append([]*kernel.Expr{ctorApp}, newDeps...))
		newCols := append(append(slices.Clone(cols[:j]), fields...), cols[j+1:]...)
		ex2 := maps.Clone(ex)
		var explicit []*kernel.Expr
		for _, fl := range fields {
			if fl.Info() == kernel.BDefault {
				explicit = append(explicit, fl)
			}
		}
		ex2[x] = example{ctor: c, fields: explicit}
		t := m.compile(newCols, sub, newDeps, g, ex2)
		// t is λ(newDeps). …: the minor premise takes the fields first.
		minors = append(minors, e.lamOver(fields, t))
	}
	cases := kernel.Const(casesName, ls...)
	t := kernel.App(cases, append(append(slices.Clone(params), motive), targs[ii.NumParams:]...)...)
	t = kernel.App(t, x)
	t = kernel.App(t, minors...)
	return kernel.LamOver(deps, kernel.App(t, deps...))
}

// headBeta applies f to args, reducing the β-redexes at the head.
func headBeta(f *kernel.Expr, args []*kernel.Expr) *kernel.Expr {
	n := 0
	for n < len(args) && f.Kind() == kernel.KLam {
		f = f.Body()
		n++
	}
	return kernel.App(kernel.Instantiate(f, args[:n]...), args[n:]...)
}
