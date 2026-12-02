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

// example describes a value that a case tree path stands for: a local
// split into a constructor with fields.
type example struct {
	ctor   kernel.Name
	fields []*kernel.Expr // the explicit ones
}

// renderExample prints the value that x stands for. listCtor tells the
// constructors of list types, whose values print as literals.
func renderExample(x *kernel.Expr, ex map[*kernel.Expr]example, listCtor func(kernel.Name) string) string {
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
	// Lists of known length as {a, b}.
	if listCtor(c.ctor) != "" {
		var elems []string
		for l, found := c, true; found; l, found = ex[l.fields[1]] {
			if listCtor(l.ctor) == "Nil" {
				return "{" + strings.Join(elems, ", ") + "}"
			}
			elems = append(elems, renderExample(l.fields[0], ex, listCtor))
		}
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
		args = append(args, renderExample(f, ex, listCtor))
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

// state is a subproblem of the case tree: rows whose patterns match the
// columns cols, under the generalized locals deps, at type goal.
type state struct {
	cols []*kernel.Expr // locals, or terms that the types determine
	rows []*row
	deps []*kernel.Expr
	goal *kernel.Expr
	ex   map[*kernel.Expr]example
}

// subst replaces the locals xs by vs in st. The generalized locals are
// replaced by fresh ones, whose types follow.
func (m *matcher) subst(st state, xs, vs []*kernel.Expr) state {
	e := m.e
	xs, vs = slices.Clone(xs), slices.Clone(vs)
	out := state{ex: st.ex}
	for _, c := range st.cols {
		out.cols = append(out.cols, m.replaceTerm(c, xs, vs))
	}
	for _, r := range st.rows {
		nr := &row{pats: r.pats, alt: r.alt, assigned: map[*kernel.Expr]*kernel.Expr{}}
		for l, v := range r.assigned {
			nr.assigned[l] = m.replaceTerm(v, xs, vs)
		}
		out.rows = append(out.rows, nr)
	}
	for _, d := range st.deps {
		nd := kernel.NewLocal(d.Name(), d.Info(), e.replace(d.Type(), xs, vs))
		out.deps = append(out.deps, nd)
		xs, vs = append(xs, d), append(vs, nd)
	}
	out.goal = e.replace(st.goal, xs, vs)
	return out
}

// replaceTerm is replace, except that a local among xs is replaced
// directly, keeping its identity when it maps to itself.
func (m *matcher) replaceTerm(t *kernel.Expr, xs, vs []*kernel.Expr) *kernel.Expr {
	if len(xs) == 0 {
		return t
	}
	return m.e.replace(t, xs, vs)
}

// compile builds the case tree for st. The result is λ(st.deps). … .
func (m *matcher) compile(st state) *kernel.Expr {
	e := m.e
	if len(st.rows) == 0 {
		// A value whose type's indices are not variables may have no
		// possible constructor: split it to find out.
		for j, x := range st.cols {
			if _, split := st.ex[x]; !split && slices.Contains(m.roots, x) && m.impossibleCandidate(x) {
				return m.split(j, st)
			}
		}
		if !m.failed {
			var parts []string
			for _, x := range m.roots {
				parts = append(parts, renderExample(x, st.ex, func(n kernel.Name) string { return e.listCtor(kernel.Const(n)) }))
			}
			e.c.errorf(m.sw.Pos(), "missing case %s", strings.Join(parts, ", "))
			e.failed, m.failed = true, true
		}
		return kernel.LamOver(st.deps, e.errorTerm(st.goal))
	}
	r := st.rows[0]
	j := slices.IndexFunc(r.pats, func(p *pat) bool { return !p.isVar() })
	if j < 0 {
		// The first row matches.
		r.alt.used = true
		for i, p := range r.pats {
			m.assignVar(r, p, st.cols[i])
		}
		var args []*kernel.Expr
		for _, l := range r.alt.locals {
			args = append(args, r.assigned[l])
		}
		return kernel.LamOver(st.deps, headBeta(r.alt.fn, append(args, st.deps...)))
	}
	x := st.cols[j]
	if x.Kind() != kernel.KFVar || x.Value() != nil {
		return m.staticSplit(j, st)
	}
	return m.split(j, st)
}

// isAt returns the entries of is at the positions of the variables in
// vars.
func isAt(is, vars []*kernel.Expr) []*kernel.Expr {
	var out []*kernel.Expr
	for k, v := range vars {
		if v != nil {
			out = append(out, is[k])
		}
	}
	return out
}

// impossibleCandidate reports whether x is a local of an inductive type
// without constructors, or of a family whose indices are not variables.
func (m *matcher) impossibleCandidate(x *kernel.Expr) bool {
	if x.Kind() != kernel.KFVar || x.Value() != nil {
		return false
	}
	ii, _, _, ok := m.e.inductiveOf(m.sw.Pos(), m.e.instantiate(x.Type()))
	return ok && (len(ii.Ctors) == 0 || ii.NumIndices > 0 && slices.Contains(m.indexVarsAll(x, ii.NumIndices), nil))
}

// indexVarsAll is indexVars, with an entry for each index.
func (m *matcher) indexVarsAll(x *kernel.Expr, n int) []*kernel.Expr {
	if vs := m.indexVars(x); vs != nil {
		return vs
	}
	return make([]*kernel.Expr, n)
}

// assignVar records the value v of the variable pattern p in row r.
func (m *matcher) assignVar(r *row, p *pat, v *kernel.Expr) {
	if p.local != nil {
		r.assigned[p.local] = v
	}
	if len(p.idx) > 0 {
		e := m.e
		_, _, args, _ := e.inductiveOf(p.pos, e.inferType(p.pos, v))
		for k, l := range p.idx {
			if l != nil {
				r.assigned[l] = args[len(args)-len(p.idx)+k]
			}
		}
	}
}

// specialize returns the rows of st that may match constructor c at
// column j, whose value becomes v: c's patterns there are replaced by
// their fields, nfields in number, and variables are assigned v.
func (m *matcher) specialize(rows []*row, j int, c kernel.Name, nfields int, v *kernel.Expr) []*row {
	var out []*row
	for _, r := range rows {
		p := r.pats[j]
		var args []*pat
		switch {
		case p.isVar():
			for range nfields {
				args = append(args, &pat{pos: p.pos})
			}
		case p.ctor == c:
			args = p.args
		default:
			continue
		}
		nr := &row{alt: r.alt, assigned: maps.Clone(r.assigned)}
		if p.isVar() {
			m.assignVar(nr, p, v)
		}
		nr.pats = append(append(slices.Clone(r.pats[:j]), args...), r.pats[j+1:]...)
		out = append(out, nr)
	}
	return out
}

// staticSplit splits column j, whose value the types determine: it must
// be a constructor application.
func (m *matcher) staticSplit(j int, st state) *kernel.Expr {
	e := m.e
	pos := st.rows[0].pats[j].pos
	c, args, ok := m.ctorView(pos, st.cols[j])
	if !ok {
		e.fail(pos, "cannot match on %s: the types determine it", e.str(e.instantiate(st.cols[j])))
	}
	cd, _ := e.c.env.Lookup(c)
	ci, _ := cd.Ctor()
	fields := args[ci.NumParams:]
	st2 := st
	st2.rows = m.specialize(st.rows, j, c, len(fields), st.cols[j])
	st2.cols = append(append(slices.Clone(st.cols[:j]), fields...), st.cols[j+1:]...)
	return m.compile(st2)
}

// ctorView returns the constructor application that t reduces to.
func (m *matcher) ctorView(pos syntax.Pos, t *kernel.Expr) (kernel.Name, []*kernel.Expr, bool) {
	e := m.e
	t = e.whnf(pos, t)
	if t.Kind() == kernel.KNatLit {
		n := t.Nat()
		if n.Sign() == 0 {
			return kernel.MkName(preludePath, "Nat", "Zero"), nil, true
		}
		return kernel.MkName(preludePath, "Nat", "Succ"), []*kernel.Expr{kernel.NatLit(n.Sub(n, big.NewInt(1)))}, true
	}
	f, args := kernel.AppArgs(t)
	if f.Kind() != kernel.KConst {
		return kernel.Name{}, nil, false
	}
	d, ok := e.c.env.Lookup(f.ConstName())
	if !ok || d.Kind() != kernel.DCtor {
		return kernel.Name{}, nil, false
	}
	return f.ConstName(), args, true
}

// dependentCols returns the columns of st other than x that are locals
// whose types mention the locals xs, directly or through each other.
func dependentCols(st state, j int, xs []*kernel.Expr) []*kernel.Expr {
	ids := map[uint64]bool{}
	for _, x := range xs {
		ids[x.ID()] = true
	}
	var out []*kernel.Expr
	for i, c := range st.cols {
		if i == j || c.Kind() != kernel.KFVar || c.Value() != nil || ids[c.ID()] {
			continue
		}
		if mentionsAny(c.Type(), ids) {
			ids[c.ID()] = true
			out = append(out, c)
		}
	}
	return out
}

// split splits column j, a local x, by the constructors of its type with
// T.CasesOn. If the indices of x's type are distinct locals, the motive
// generalizes them with x; otherwise it takes equations between the
// indices, which each case solves.
func (m *matcher) split(j int, st state) *kernel.Expr {
	e := m.e
	pos := m.sw.Pos()
	if len(st.rows) > 0 {
		pos = st.rows[0].pats[j].pos
	}
	x := st.cols[j]
	xty := e.instantiate(x.Type())
	ii, f, targs, ok := e.inductiveOf(pos, xty)
	if !ok {
		e.fail(pos, "cannot switch on a value of type %s: it is not an inductive type", e.str(xty))
	}
	params, idx := targs[:ii.NumParams], targs[ii.NumParams:]
	vars := m.indexVarsAll(x, ii.NumIndices) // per index: a variable, or nil
	gen := nonNil(vars)
	direct := !slices.Contains(vars, nil)
	// Columns whose types depend on x or its variable indices are
	// generalized too.
	extra := dependentCols(st, j, append(slices.Clone(gen), x))
	for _, g := range gen {
		if k := slices.Index(st.cols, g); k >= 0 {
			for _, r := range st.rows {
				if !r.pats[k].isVar() {
					e.fail(r.pats[k].pos, "cannot match on %s: it is an index of the type of %s", g.Name(), x.Name())
				}
			}
		}
	}
	// If the indices are not all variables, and the result depends on x,
	// the motive keeps x, with an equation HEq(y, x) that each case
	// solves last, once the index equations make the types agree.
	xid := map[uint64]bool{x.ID(): true}
	dep := !direct && (slices.ContainsFunc(extra, func(c *kernel.Expr) bool { return mentionsAny(c.Type(), xid) }) ||
		mentionsAny(e.instantiate(st.goal), xid) ||
		slices.ContainsFunc(st.deps, func(d *kernel.Expr) bool { return mentionsAny(e.instantiate(d.Type()), xid) }))
	if dep {
		vars = make([]*kernel.Expr, len(vars))
		gen = nil
		extra = dependentCols(st, j, []*kernel.Expr{x})
	}

	// The motive takes the indices is and the value y. The variable
	// indices are generalized; the others are given by equations
	// (is_k == idx_k), which each case solves.
	ts, _ := open(instantiatePis(e.typeOfConst(f), params), ii.NumIndices)
	is := make([]*kernel.Expr, len(ts))
	for k, t := range ts {
		name := t.Name()
		if vars[k] != nil {
			name = vars[k].Name()
		}
		is[k] = kernel.NewLocal(name, kernel.BDefault, replace(t.Type(), ts[:k], is[:k]))
	}
	y := kernel.NewLocal(x.Name(), kernel.BDefault, kernel.App(f, append(slices.Clone(params), is...)...))
	var eqs, refls []*kernel.Expr
	for k, g := range vars {
		if g != nil {
			continue
		}
		l := e.sortOf(m.sw, is[k].Type())
		target := e.replace(idx[k], gen, isAt(is, vars))
		eqs = append(eqs, kernel.NewLocal("h", kernel.BDefault, kernel.App(preludeConst("Eq", l), is[k].Type(), is[k], target)))
		refls = append(refls, kernel.App(preludeConst("Eq.Refl", l), ts[k].Type(), idx[k]))
	}
	body0 := e.piOver(extra, e.piOver(st.deps, st.goal))
	var motiveBody *kernel.Expr
	var hx *kernel.Expr
	if dep {
		xl := e.sortOf(m.sw, xty)
		hx = kernel.NewLocal("h", kernel.BDefault, kernel.App(preludeConst("HEq", xl), y.Type(), y, xty, x))
		motiveBody = e.piOver(append(slices.Clone(eqs), hx), body0)
		refls = append(refls, kernel.App(preludeConst("HEq.Refl", xl), xty, x))
	} else {
		motiveBody = e.piOver(eqs, e.replace(body0, append(slices.Clone(gen), x), append(isAt(is, vars), y)))
	}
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
		e.fail(m.sw.Pos(), "cannot take apart a proof of %s to produce a value of type %s: a proof of a proposition (Prop) can only produce proofs (§8.4)",
			e.str(xty), e.str(e.instantiate(st.goal)))
	}
	motive := e.lamOver(append(slices.Clone(is), y), motiveBody)

	var minors []*kernel.Expr
	for _, c := range ii.Ctors {
		ct := instantiatePis(e.typeOfConst(kernel.Const(c, f.Levels()...)), params)
		fields0, res := open(ct, -1)
		fields := m.nameFields(fields0, st.rows, j, c)
		res = replace(res, fields0, fields)
		_, rargs := kernel.AppArgs(res)
		cidx := rargs[ii.NumParams:]
		ctorApp := kernel.App(kernel.Const(c, f.Levels()...), append(slices.Clone(params), fields...)...)

		sub := st
		sub.rows = m.specialize(st.rows, j, c, len(fields), ctorApp)
		sub.cols = append(append(slices.Clone(st.cols[:j]), fields...), st.cols[j+1:]...)
		ex := maps.Clone(st.ex)
		var explicit []*kernel.Expr
		for _, fl := range fields {
			if fl.Info() == kernel.BDefault {
				explicit = append(explicit, fl)
			}
		}
		ex[x] = example{ctor: c, fields: explicit}
		sub.ex = ex
		// The generalized columns, introduced again.
		newExtra := make([]*kernel.Expr, len(extra))
		from, to := append([]*kernel.Expr{x}, gen...), append([]*kernel.Expr{ctorApp}, isAt(cidx, vars)...)
		if dep {
			from, to = nil, nil
		}
		for k, c := range extra {
			newExtra[k] = kernel.NewLocal(c.Name(), c.Info(), e.replace(c.Type(), from, to))
			from, to = append(from, c), append(to, newExtra[k])
		}
		sub = m.subst(sub, from, to)
		var body *kernel.Expr
		if direct {
			body = m.compile(sub)
		} else {
			var pending []*kernel.Expr
			for _, h := range eqs {
				pending = append(pending, replace(h.Type(), is, cidx))
			}
			if dep {
				pending = append(pending, replace(hx.Type(), append(slices.Clone(is), y), append(slices.Clone(cidx), ctorApp)))
			}
			body = m.solve(sub, pending)
		}
		minors = append(minors, e.lamOver(append(fields, newExtra...), body))
	}
	t := kernel.App(kernel.Const(casesName, ls...), append(append(slices.Clone(params), motive), idx...)...)
	t = kernel.App(kernel.App(t, x), minors...)
	t = kernel.App(t, refls...)
	t = kernel.App(t, extra...)
	return kernel.LamOver(st.deps, kernel.App(t, st.deps...))
}

// nameFields names the fields of constructor c after the variables that
// the first row matching c at column j binds to them, for messages.
func (m *matcher) nameFields(fields []*kernel.Expr, rows []*row, j int, c kernel.Name) []*kernel.Expr {
	for _, r := range rows {
		p := r.pats[j]
		if p.ctor != c || len(p.args) != len(fields) {
			continue
		}
		out := slices.Clone(fields)
		for i, a := range p.args {
			if a.local != nil && a.local.Name() != "_" {
				out[i] = kernel.NewLocal(a.local.Name(), fields[i].Info(), replace(fields[i].Type(), fields[:i], out[:i]))
			} else if i > 0 {
				out[i] = kernel.NewLocal(fields[i].Name(), fields[i].Info(), replace(fields[i].Type(), fields[:i], out[:i]))
			}
		}
		return out
	}
	return fields
}

// solve solves the index equations pending, one by one, and then goes on
// with the case tree of st. The result has type Π(pending). Π(st.deps).
// st.goal: the equations are its first parameters.
func (m *matcher) solve(st state, pending []*kernel.Expr) *kernel.Expr {
	e := m.e
	if len(pending) == 0 {
		return m.compile(st)
	}
	pos := m.sw.Pos()
	h := kernel.NewLocal("h", kernel.BDefault, pending[0])
	rest := pending[1:]
	// The type of what remains, P = Π(rest). Π(deps). goal.
	P := func(st state, rest []*kernel.Expr) *kernel.Expr {
		r := e.piOver(st.deps, st.goal)
		for k := len(rest) - 1; k >= 0; k-- {
			r = kernel.Pi("h", kernel.BDefault, rest[k], r)
		}
		return r
	}
	f, args := kernel.AppArgs(pending[0])
	if f.ConstName().Last() == "HEq" {
		if !e.isDefEq(pos, args[0], args[2]) {
			e.fail(pos, "cannot solve the equation %s, between values of different types", e.str(e.instantiate(pending[0])))
		}
		if e.isDefEq(pos, args[1], args[3]) {
			return e.lamOver([]*kernel.Expr{h}, m.solve(st, rest))
		}
		// At one type, HEq is Eq.
		eq := kernel.App(preludeConst("Eq", f.Levels()...), args[0], args[1], args[3])
		toEq := kernel.App(preludeConst("HEq.ToEq", f.Levels()...), args[0], args[1], args[3], h)
		return e.lamOver([]*kernel.Expr{h}, kernel.App(m.solve(st, append([]*kernel.Expr{eq}, rest...)), toEq))
	}
	A, a, b := args[0], args[1], args[2]
	// Deletion.
	if e.isDefEq(pos, a, b) {
		return e.lamOver([]*kernel.Expr{h}, m.solve(st, rest))
	}
	ca, aargs, aok := m.ctorView(pos, a)
	cb, bargs, bok := m.ctorView(pos, b)
	if aok && bok {
		ii, tf, targs, _ := e.inductiveOf(pos, A)
		nc := tf.ConstName().Append("NoConfusion")
		if _, ok := e.c.env.Lookup(nc); !ok {
			e.fail(pos, "cannot solve the equation %s: %s is not declared", e.str(pending[0]), nc.Last())
		}
		p := P(st, rest)
		pl := e.sortLevel(m.sw, p, e.inferType(pos, p))
		ncApp := func(proof *kernel.Expr) *kernel.Expr {
			return kernel.App(kernel.Const(nc, append([]*kernel.Level{pl}, tf.Levels()...)...),
				append(slices.Clone(targs), p, a, b, proof)...)
		}
		if ca != cb {
			// Conflict: the case is impossible.
			return e.lamOver([]*kernel.Expr{h}, ncApp(h))
		}
		// Injection: the fields are equal.
		cd, _ := e.c.env.Lookup(ca)
		ci, _ := cd.Ctor()
		fieldEqs := m.fieldEqs(pos, ca, tf, targs[:ii.NumParams], aargs[ci.NumParams:], bargs[ci.NumParams:])
		inner := m.solve(st, append(fieldEqs, rest...))
		return e.lamOver([]*kernel.Expr{h}, kernel.App(ncApp(h), inner))
	}
	// Solution: a local on one side, not in the other.
	v, t, right := m.solvable(st, a, b), b, false
	if v == nil {
		v, t, right = m.solvable(st, b, a), a, true
	}
	if v == nil {
		e.fail(pos, "cannot solve the equation %s", e.str(e.instantiate(pending[0])))
	}
	// Revert the columns that depend on v, and substitute t for v.
	S := dependentCols(st, -1, []*kernel.Expr{v})
	R := func(b *kernel.Expr) *kernel.Expr {
		r := P(st, rest)
		r = e.piOver(S, r)
		return e.replace(r, []*kernel.Expr{v}, []*kernel.Expr{b})
	}
	newS := make([]*kernel.Expr, len(S))
	from, to := []*kernel.Expr{v}, []*kernel.Expr{t}
	for k, c := range S {
		newS[k] = kernel.NewLocal(c.Name(), c.Info(), e.replace(c.Type(), from, to))
		from, to = append(from, c), append(to, newS[k])
	}
	st2 := m.subst(st, from, to)
	var rest2 []*kernel.Expr
	for _, r := range rest {
		rest2 = append(rest2, e.replace(r, from, to))
	}
	mterm := e.lamOver(newS, m.solve(st2, rest2)) // : R(t)
	al := e.sortOf(m.sw, A)
	bv := kernel.NewLocal("b", kernel.BDefault, A)
	var rec *kernel.Expr
	if right {
		// h : t == v.
		hb := kernel.NewLocal("h", kernel.BDefault, kernel.App(preludeConst("Eq", al), A, t, bv))
		mot := e.lamOver([]*kernel.Expr{bv, hb}, R(bv))
		rl := e.sortLevel(m.sw, R(v), e.inferType(pos, R(v)))
		rec = kernel.App(preludeConst("Eq.Rec", rl, al), A, t, mot, mterm, v, h)
	} else {
		// h : v == t.
		hb := kernel.NewLocal("h", kernel.BDefault, kernel.App(preludeConst("Eq", al), A, v, bv))
		body := kernel.Pi("r", kernel.BDefault, R(bv), R(v))
		mot := e.lamOver([]*kernel.Expr{bv, hb}, body)
		rl := e.sortLevel(m.sw, body, e.inferType(pos, body))
		id := kernel.Lam("r", kernel.BDefault, R(v), kernel.BVar(0))
		rec = kernel.App(kernel.App(preludeConst("Eq.Rec", rl, al), A, v, mot, id, t, h), mterm)
	}
	return e.lamOver([]*kernel.Expr{h}, kernel.App(rec, S...))
}

// solvable returns the local that v reduces to if the equation v == t can
// be solved for it: it is not in t, and what depends on it can be
// generalized. Otherwise it returns nil.
func (m *matcher) solvable(st state, v, t *kernel.Expr) *kernel.Expr {
	e := m.e
	v = e.whnf(m.sw.Pos(), v)
	if v.Kind() != kernel.KFVar || v.Value() != nil || e.metaOf(v) != nil {
		return nil
	}
	if mentionsAny(e.instantiate(t), map[uint64]bool{v.ID(): true}) {
		return nil
	}
	// A local from outside the switch must have no dependents there,
	// other than those the switch generalizes, and the scrutinees, which
	// the result does not depend on.
	for _, b := range e.scope {
		if b.fvar == v {
			ids := map[uint64]bool{v.ID(): true}
			for _, y := range e.scope {
				if y.fvar != nil && y.fvar != v && !slices.Contains(st.deps, y.fvar) && !slices.Contains(m.roots, y.fvar) &&
					mentionsAny(e.instantiate(y.fvar.Type()), ids) {
					return nil
				}
			}
		}
	}
	return v
}

// fieldEqs returns the equations between the fields as and bs of two
// applications of constructor c, as NoConfusionType states them: HEq for
// a field whose type depends on earlier fields, Eq otherwise, and none
// for proofs.
func (m *matcher) fieldEqs(pos syntax.Pos, c kernel.Name, tf *kernel.Expr, params, as, bs []*kernel.Expr) []*kernel.Expr {
	e := m.e
	ct := instantiatePis(e.typeOfConst(kernel.Const(c, tf.Levels()...)), params)
	canon, _ := open(ct, -1)
	var out []*kernel.Expr
	for k := range as {
		ta := e.inferType(pos, as[k])
		l := e.sortOf(m.sw, ta)
		if kernel.LevelEquiv(e.instLevel(l), kernel.LZero()) {
			continue
		}
		if kernel.Abstract(canon[k].Type(), canon[:k]...).HasLooseBVars() {
			tb := e.inferType(pos, bs[k])
			out = append(out, kernel.App(preludeConst("HEq", l), ta, as[k], tb, bs[k]))
		} else {
			out = append(out, kernel.App(preludeConst("Eq", l), ta, as[k], bs[k]))
		}
	}
	return out
}

// betaHead reduces the β-redexes at the head of t.
func betaHead(t *kernel.Expr) *kernel.Expr {
	for {
		f, args := kernel.AppArgs(t)
		if f.Kind() != kernel.KLam || len(args) == 0 {
			return t
		}
		t = headBeta(f, args)
	}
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
