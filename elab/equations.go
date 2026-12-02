package elab

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// Equation theorems of recursive functions (§8.6) live in the namespace
// of their function: f.Eq1, f.Eq2, …, and f.Unfold.

// isEquationName reports whether s is reserved in a function's namespace.
func isEquationName(s string) bool {
	if s == "Unfold" {
		return true
	}
	n, ok := strings.CutPrefix(s, "Eq")
	if !ok || n == "" || n[0] == '0' {
		return false
	}
	for _, r := range n {
		if r < '0' || r > '9' {
			return false
		}
	}
	return true
}

// addEquation adds the theorem name: ty, proved by val, to the namespace
// of the function obj.
func (c *checker) addEquation(obj *Object, name string, lps []string, ty, val *kernel.Expr) error {
	kn := obj.KName.Append(name)
	if err := c.addTheorem(kn, lps, ty, val); err != nil {
		return err
	}
	if obj.Members == nil {
		obj.Members = map[string]*Object{}
	}
	obj.Members[name] = &Object{Kind: ObjTheorem, Name: name, KName: kn, Pos: obj.Pos, Parent: obj, state: stateDone}
	return nil
}

// equationHook, if set, runs after a group of functions is added. Tests
// use it to declare equations by hand.
var equationHook func(c *checker, objs []*Object)

// equations adds the equation theorems of a group of functions just added.
func (c *checker) equations(ms []*member) {
	if equationHook != nil {
		var objs []*Object
		for _, m := range ms {
			objs = append(objs, m.di.obj)
		}
		equationHook(c, objs)
	}
}

// funcNamespace returns the function or theorem that x names, as f or
// T.f, if no local shadows it.
func (e *elab) funcNamespace(x syntax.Expr) *Object {
	var obj *Object
	switch x := x.(type) {
	case *syntax.Name:
		if e.local(x.Name) != nil {
			return nil
		}
		obj = e.c.lookup(x.Name)
	case *syntax.Select:
		if m := e.qualifiedMethod(x); m != nil {
			obj = m
		} else if n, ok := e.isImportName(x.X); ok {
			obj, _ = e.c.qualified(n, x.Sel)
		} else if t := e.namespace(x.X); t != nil {
			obj = e.c.method(t, x.Sel.Name)
		}
	}
	if obj != nil && (obj.Kind == ObjFunc || obj.Kind == ObjTheorem) {
		return obj
	}
	return nil
}

// equation resolves f.Eq1 or T.f.Eq1: a member of a function's namespace.
// It returns nil if x.X is not a function, or x.Sel is neither a member
// nor a reserved name, so that x is a selector on a value.
func (e *elab) equation(x *syntax.Select) *Object {
	f := e.funcNamespace(x.X)
	if f == nil {
		return nil
	}
	if m := f.Members[x.Sel.Name]; m != nil {
		return m
	}
	if isEquationName(x.Sel.Name) {
		e.fail(x.Sel.Pos(), "undefined: %s.%s", e.qualifiedName(x.X), x.Sel.Name)
	}
	return nil
}

// maxEquations limits the leaf equations of a function (§8.6).
const maxEquations = 64

// branch is a case of a split: its leaf, the constructor's fields, and
// the extra arguments of the split at the case.
type branch struct {
	leaf
	fields, extra []*kernel.Expr
}

// leaf is a leaf of the case tree of a body: the body's value when its
// binders match the patterns.
type leaf struct {
	locals []*kernel.Expr // the pattern variables
	pats   []*kernel.Expr // per binder of the function, its pattern
	value  *kernel.Expr
}

// leaves walks the case tree of body, whose binders are xs: the T.CasesOn
// applications on the binders and on the fields that the cases bind. It
// returns nil if there are more than maxEquations leaves, if it meets a
// split it cannot follow, or if the body does not split.
func (c *checker) leaves(tc *kernel.TypeChecker, xs []*kernel.Expr, body *kernel.Expr) []leaf {
	var out []leaf
	var walk func(l leaf) bool
	walk = func(l leaf) bool {
		t := l.value
		for {
			if t.Kind() == kernel.KLet {
				t = kernel.Instantiate(t.Body(), t.Value())
				continue
			}
			if f, args := kernel.AppArgs(t); f.Kind() == kernel.KLam && len(args) > 0 {
				t = headBeta(f, args)
				continue
			}
			break
		}
		l.value = t
		subs, _, _ := c.splitLeaf(tc, l)
		if subs == nil && isCasesApp(t) {
			subs = c.splitIndexed(tc, l)
		}
		if f, _ := kernel.AppArgs(t); subs == nil && f.Kind() == kernel.KConst && f.ConstName().Last() == "CasesOn" && !c.casesOnTerm(t) {
			return false // a case split that the equations cannot state
		}
		if subs == nil {
			if c.stuckCases(t) {
				return false
			}
			if len(out) == maxEquations {
				return false
			}
			out = append(out, l)
			return true
		}
		for _, s := range subs {
			if !walk(s.leaf) {
				return false
			}
		}
		return true
	}
	if !walk(leaf{locals: xs, pats: xs, value: body}) || len(out) == 1 && slices.Equal(out[0].pats, xs) {
		return nil
	}
	return out
}

// casesOnTerm reports whether t is a T.CasesOn on a term that is not a
// local, as switch p(x) {…}: the equation keeps it in its right side.
func (c *checker) casesOnTerm(t *kernel.Expr) bool {
	f, args := kernel.AppArgs(t)
	d, ok := c.env.Lookup(f.ConstName().Prefix())
	if !ok {
		return false
	}
	ii, ok := d.Inductive()
	if !ok || ii.NumIndices > 0 {
		return false
	}
	np := ii.NumParams
	if len(args) < np+2+len(ii.Ctors) {
		return false
	}
	z := args[np+1]
	return z.Kind() != kernel.KFVar
}

// splitLeaf splits l at its value T.CasesOn(params, motive, indices, z,
// minors…)(extra…), where z and the indices are distinct pattern
// variables and the extra arguments are locals, into one leaf per
// constructor. It returns nil for other values.
func (c *checker) splitLeaf(tc *kernel.TypeChecker, l leaf) ([]branch, *kernel.Expr, bool) {
	if isCasesApp(l.value) {
		if bs := c.splitLeafAt(tc, l, l.value, true); bs != nil {
			return bs, l.value, true
		}
		// Extra arguments that are not locals: substitute and compute.
		if bs := c.splitLeafAt(tc, l, l.value, false); bs != nil {
			return bs, l.value, false
		}
		return nil, nil, false
	}
	bs, at := c.splitBelow(tc, l)
	return bs, at, false
}

// splitBelow splits l at a T.CasesOn below the head of its value.
func (c *checker) splitBelow(tc *kernel.TypeChecker, l leaf) ([]branch, *kernel.Expr) {
	// A split below the head, as in Nat.Succ(switch n {…}): split on its
	// local, after which it computes.
	var out []branch
	var at *kernel.Expr
	forEachExpr(l.value, func(x *kernel.Expr) bool {
		if out != nil || x.HasLooseBVars() || !x.HasFVar() {
			return false
		}
		if isCasesApp(x) {
			if bs := c.splitLeafAt(tc, l, x, false); bs != nil {
				out, at = bs, x
				return false
			}
		}
		return true
	})
	return out, at
}

func isCasesApp(t *kernel.Expr) bool {
	f, _ := kernel.AppArgs(t)
	return f.Kind() == kernel.KConst && f.ConstName().Last() == "CasesOn"
}

// splitLeafAt splits l at the T.CasesOn application cases, which is its
// value if head, or a subterm of it.
func (c *checker) splitLeafAt(tc *kernel.TypeChecker, l leaf, cases *kernel.Expr, head bool) []branch {
	f, args := kernel.AppArgs(cases)
	tname := f.ConstName().Prefix()
	d, ok := c.env.Lookup(tname)
	if !ok {
		return nil
	}
	ii, ok := d.Inductive()
	if !ok {
		return nil
	}
	cd, _ := c.env.Lookup(f.ConstName())
	tls := f.Levels()
	if len(cd.LevelParams()) > len(d.LevelParams()) {
		tls = tls[1:]
	}
	np, ni, nc := ii.NumParams, ii.NumIndices, len(ii.Ctors)
	if len(args) < np+2+ni+nc {
		return nil
	}
	z := args[np+1+ni]
	from := []*kernel.Expr{z}
	for _, i := range args[np+1 : np+1+ni] {
		from = append(from, i)
	}
	for k, x := range from {
		if x.Kind() != kernel.KFVar || x.Value() != nil || !slices.Contains(l.locals, x) || slices.Contains(from[:k], x) {
			return nil
		}
	}
	extra := args[np+2+ni+nc:]
	if head {
		for _, x := range extra {
			if x.Kind() != kernel.KFVar || !slices.Contains(l.locals, x) {
				return nil // index equations, or computed arguments
			}
		}
	} else {
		extra = dependentLocals(l.locals, from)
	}
	params := args[:np]
	var out []branch
	for ci, ctor := range ii.Ctors {
		ct := instantiatePis(c.ctorType(ctor, tls), params)
		fields, res := open(ct, -1)
		minor := args[np+2+ni+ci]
		// Name the fields as the case does.
		m := minor
		for k := range fields {
			if m.Kind() != kernel.KLam {
				break
			}
			if n := m.Name(); n != fields[k].Name() {
				nf := kernel.NewLocal(n, fields[k].Info(), fields[k].Type())
				for q := k + 1; q < len(fields); q++ {
					fields[q] = kernel.NewLocal(fields[q].Name(), fields[q].Info(), replace(fields[q].Type(), fields[k:k+1], []*kernel.Expr{nf}))
				}
				res = replace(res, fields[k:k+1], []*kernel.Expr{nf})
				fields[k] = nf
			}
			m = m.Body()
		}
		_, rargs := kernel.AppArgs(res)
		ctorApp := kernel.App(kernel.Const(ctor, tls...), append(slices.Clone(params), fields...)...)
		src := slices.Clone(from)
		dst := append([]*kernel.Expr{ctorApp}, rargs[np:]...)
		// The pattern variables: z's fields replace z, the indices go,
		// and the later ones are retyped.
		var locals []*kernel.Expr
		for _, x := range l.locals {
			switch {
			case x == z:
				locals = append(locals, fields...)
			case slices.Contains(from, x):
			default:
				ty := replace(x.Type(), src, dst)
				if !kernel.Equal(ty, x.Type()) {
					y := kernel.NewLocal(x.Name(), x.Info(), ty)
					src, dst = append(src, x), append(dst, y)
					x = y
				}
				locals = append(locals, x)
			}
		}
		if !ordered(locals) {
			return nil
		}
		var body *kernel.Expr
		if head {
			body = replace(headBeta(minor, append(slices.Clone(fields), extra...)), src, dst)
		} else {
			body = reduceCases(tc, replace(l.value, src, dst))
		}
		out = append(out, branch{leaf{locals: locals, pats: replaceAll(l.pats, src, dst), value: body}, fields, replaceAll(extra, src, dst)})
	}
	return out
}

// splitIndexed splits l at its value T.CasesOn(params, motive, indices,
// z, minors…)(equations…), where the indices are not variables: the case
// of a constructor whose indices match them, solving for its fields, has
// the constructor in place of z; a constructor whose indices conflict
// with them has no case. It returns nil if some indices neither match nor
// conflict. The cases' proofs need no split, so this serves the leaf
// equations only.
func (c *checker) splitIndexed(tc *kernel.TypeChecker, l leaf) []branch {
	f, args := kernel.AppArgs(l.value)
	d, ok := c.env.Lookup(f.ConstName().Prefix())
	if !ok {
		return nil
	}
	ii, ok := d.Inductive()
	if !ok {
		return nil
	}
	cd, _ := c.env.Lookup(f.ConstName())
	tls := f.Levels()
	if len(cd.LevelParams()) > len(d.LevelParams()) {
		tls = tls[1:]
	}
	np, ni, nc := ii.NumParams, ii.NumIndices, len(ii.Ctors)
	if len(args) < np+2+ni+nc {
		return nil
	}
	z := args[np+1+ni]
	idx := args[np+1 : np+1+ni]
	if z.Kind() != kernel.KFVar || z.Value() != nil || !slices.Contains(l.locals, z) {
		return nil
	}
	params := args[:np]
	var out []branch
	for _, ctor := range ii.Ctors {
		fields, res := open(instantiatePis(c.ctorType(ctor, tls), params), -1)
		_, rargs := kernel.AppArgs(res)
		vars := map[uint64]bool{}
		for _, fl := range fields {
			vars[fl.ID()] = true
		}
		sub := map[uint64]*kernel.Expr{}
		conflict, unknown := false, false
		for k := range idx {
			switch matchIndex(rargs[np+k], idx[k], vars, sub) {
			case matchConflict:
				conflict = true
			case matchUnknown:
				unknown = true
			}
		}
		if conflict {
			continue
		}
		if unknown {
			return nil
		}
		// The fields that the indices determine go; the others remain.
		var from, to, kept []*kernel.Expr
		for _, fl := range fields {
			if v, ok := sub[fl.ID()]; ok {
				from, to = append(from, fl), append(to, v)
				continue
			}
			nf := kernel.NewLocal(fl.Name(), fl.Info(), replace(fl.Type(), from, to))
			from, to = append(from, fl), append(to, nf)
			kept = append(kept, nf)
		}
		ctorApp := replace(kernel.App(kernel.Const(ctor, tls...), append(slices.Clone(params), fields...)...), from, to)
		src, dst := []*kernel.Expr{z}, []*kernel.Expr{ctorApp}
		var locals []*kernel.Expr
		for _, x := range l.locals {
			if x == z {
				locals = append(locals, kept...)
				continue
			}
			ty := replace(x.Type(), src, dst)
			if !kernel.Equal(ty, x.Type()) {
				y := kernel.NewLocal(x.Name(), x.Info(), ty)
				src, dst = append(src, x), append(dst, y)
				x = y
			}
			locals = append(locals, x)
		}
		if !ordered(locals) {
			return nil
		}
		body := c.reduceHead(tc, replace(l.value, src, dst))
		out = append(out, branch{leaf{locals: locals, pats: replaceAll(l.pats, src, dst), value: body}, kept, nil})
	}
	return out
}

type matchResult int

const (
	matchOK matchResult = iota
	matchConflict
	matchUnknown
)

// matchIndex matches the index p of a constructor, over the variables
// vars, against t, extending sub.
func matchIndex(p, t *kernel.Expr, vars map[uint64]bool, sub map[uint64]*kernel.Expr) matchResult {
	if p.Kind() == kernel.KFVar && vars[p.ID()] {
		if v, ok := sub[p.ID()]; ok {
			if kernel.Equal(v, t) {
				return matchOK
			}
			return matchUnknown
		}
		sub[p.ID()] = t
		return matchOK
	}
	if kernel.Equal(p, t) {
		return matchOK
	}
	bp, kp, okp := natView(p)
	bt, kt, okt := natView(t)
	zero := func(x *kernel.Expr) bool {
		return x.Kind() == kernel.KNatLit && x.Nat().Sign() == 0 || isPrelude(x, "Nat.Zero")
	}
	switch {
	case okp && okt:
		m := min(kp, kt)
		rebuild := func(b *kernel.Expr, k uint64) *kernel.Expr {
			if b == nil {
				return kernel.NatLitU(k)
			}
			if k == 0 {
				return b
			}
			return kernel.App(preludeConst("Nat.Add"), b, kernel.NatLitU(k))
		}
		if bp == nil && bt == nil {
			if kp == kt {
				return matchOK
			}
			return matchConflict
		}
		if bp == nil && kp < kt || bt == nil && kt < kp {
			return matchConflict
		}
		return matchIndex(rebuild(bp, kp-m), rebuild(bt, kt-m), vars, sub)
	case okp && zero(t), okt && zero(p):
		return matchConflict
	}
	fp, ap := kernel.AppArgs(p)
	ft, at := kernel.AppArgs(t)
	if fp.Kind() == kernel.KConst && ft.Kind() == kernel.KConst && len(ap) == len(at) && fp.ConstName() == ft.ConstName() {
		for i := range ap {
			if r := matchIndex(ap[i], at[i], vars, sub); r != matchOK {
				return r
			}
		}
		return matchOK
	}
	return matchUnknown
}

// dependentLocals returns the locals of ls, other than xs, whose types
// depend on xs, directly or not, in order.
func dependentLocals(ls, xs []*kernel.Expr) []*kernel.Expr {
	ids := map[uint64]bool{}
	for _, x := range xs {
		ids[x.ID()] = true
	}
	var out []*kernel.Expr
	for _, l := range ls {
		if !ids[l.ID()] && mentionsAny(l.Type(), ids) {
			ids[l.ID()] = true
			out = append(out, l)
		}
	}
	return out
}

// reduceHead reduces t at its head, unfolding the derived constants that
// case analysis and the solution of index equations use: a CasesOn only
// on a constructor.
func (c *checker) reduceHead(tc *kernel.TypeChecker, t *kernel.Expr) *kernel.Expr {
	for range 100 {
		r, err := tc.WHNFCore(t)
		if err != nil {
			return t
		}
		f, args := kernel.AppArgs(r)
		if f.Kind() != kernel.KConst {
			return r
		}
		switch f.ConstName().Last() {
		case "NoConfusion", "NoConfusionType":
		case "CasesOn":
			if !c.onCtor(tc, f, args) {
				return r
			}
		default:
			return r
		}
		u, err := tc.Unfold(r)
		if err != nil || u == r {
			return r
		}
		t = u
	}
	return t
}

// onCtor reports whether the T.CasesOn application f(args) has a
// constructor or a numeral as its major premise.
func (c *checker) onCtor(tc *kernel.TypeChecker, f *kernel.Expr, args []*kernel.Expr) bool {
	d, ok := c.env.Lookup(f.ConstName().Prefix())
	if !ok {
		return false
	}
	ii, ok := d.Inductive()
	k := ii.NumParams + 1 + ii.NumIndices
	if !ok || k >= len(args) {
		return false
	}
	m, err := tc.WHNF(args[k])
	if err != nil {
		return false
	}
	if m.Kind() == kernel.KNatLit {
		return true
	}
	h, _ := kernel.AppArgs(m)
	if h.Kind() != kernel.KConst {
		return false
	}
	hd, ok := c.env.Lookup(h.ConstName())
	_, isCtor := hd.Ctor()
	return ok && isCtor
}

// reduceCases reduces the T.CasesOn applications of t whose major premise
// is a constructor.
func reduceCases(tc *kernel.TypeChecker, t *kernel.Expr) *kernel.Expr {
	var rec func(t *kernel.Expr) *kernel.Expr
	rec = func(t *kernel.Expr) *kernel.Expr {
		switch t.Kind() {
		case kernel.KApp:
			f, args := kernel.AppArgs(t)
			for i, a := range args {
				args[i] = rec(a)
			}
			t = kernel.App(rec(f), args...)
			if isCasesApp(t) {
				if r, err := tc.Unfold(t); err == nil && r != t {
					if r2, err := tc.WHNFCore(r); err == nil && !isRecApp(r2) {
						return rec(r2)
					}
				}
			}
			return t
		case kernel.KLam:
			return kernel.Lam(t.Name(), t.Info(), rec(t.Type()), rec(t.Body()))
		case kernel.KPi:
			return kernel.Pi(t.Name(), t.Info(), rec(t.Type()), rec(t.Body()))
		case kernel.KLet:
			return kernel.Let(t.Name(), rec(t.Type()), rec(t.Value()), rec(t.Body()))
		case kernel.KProj:
			return kernel.Proj(t.ConstName(), t.Index(), rec(t.Arg()))
		}
		return t
	}
	return rec(t)
}

// isRecApp reports whether t is stuck on an eliminator.
func isRecApp(t *kernel.Expr) bool {
	f, _ := kernel.AppArgs(t)
	return f.Kind() == kernel.KConst && f.ConstName().Last() == "Rec"
}

// stuckCases reports whether t has a T.CasesOn on a local: compiling the
// recursion has rewritten it, so that the equations at t do not hold by
// computation.
func (c *checker) stuckCases(t *kernel.Expr) bool {
	found := false
	forEachExpr(t, func(x *kernel.Expr) bool {
		if found {
			return false
		}
		f, args := kernel.AppArgs(x)
		if f.Kind() != kernel.KConst || f.ConstName().Last() != "CasesOn" {
			return true
		}
		d, ok := c.env.Lookup(f.ConstName().Prefix())
		if !ok {
			return true
		}
		ii, ok := d.Inductive()
		if k := ii.NumParams + 1 + ii.NumIndices; ok && k < len(args) && args[k].Kind() == kernel.KFVar {
			found = true
		}
		return !found
	})
	return found
}

// ctorType returns the type of the constructor ctor at the levels ls.
func (c *checker) ctorType(ctor kernel.Name, ls []*kernel.Level) *kernel.Expr {
	d, _ := c.env.Lookup(ctor)
	return kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), ls)
}

// ordered reports whether the type of each local mentions only the
// locals before it, of those in xs.
func ordered(xs []*kernel.Expr) bool {
	ids := map[uint64]bool{}
	for _, x := range xs {
		ids[x.ID()] = true
	}
	for _, x := range xs {
		delete(ids, x.ID())
		if mentionsAny(x.Type(), ids) {
			return false
		}
	}
	return true
}

// natPattern writes the natural numbers of a pattern as numerals and
// n + k, as the source does.
func natPattern(t *kernel.Expr) *kernel.Expr {
	zero := kernel.MkName(preludePath, "Nat", "Zero")
	succ := kernel.MkName(preludePath, "Nat", "Succ")
	k := 0
	for {
		f, args := kernel.AppArgs(t)
		if f.Kind() != kernel.KConst || f.ConstName() != succ || len(args) != 1 {
			break
		}
		t = args[0]
		k++
	}
	f, args := kernel.AppArgs(t)
	switch {
	case f.Kind() == kernel.KConst && f.ConstName() == zero && len(args) == 0:
		return kernel.NatLitU(uint64(k))
	case t.Kind() == kernel.KNatLit:
		return kernel.NatLit(new(big.Int).Add(t.Nat(), big.NewInt(int64(k))))
	}
	for i, a := range args {
		args[i] = natPattern(a)
	}
	t = kernel.App(f, args...)
	if k > 0 {
		return kernel.App(preludeConst("Nat.Add"), t, kernel.NatLitU(uint64(k)))
	}
	return t
}

// eqns states and proves the equations of one function.
type eqns struct {
	c   *checker
	e   *elab // the function's, for switch compilation
	obj *Object
	lps []string
	ls  []*kernel.Level
	xs  []*kernel.Expr // its binders
	r   *kernel.Expr   // its result type
	wf  bool
	tc  *kernel.TypeChecker
}

// equal returns lhs == rhs at type ty.
func (q *eqns) equal(ty, lhs, rhs *kernel.Expr) (*kernel.Expr, *kernel.Level, error) {
	s, err := q.tc.Infer(ty)
	if err == nil {
		s, err = q.tc.WHNF(s)
	}
	if err != nil {
		return nil, nil, err
	}
	return kernel.App(preludeConst("Eq", s.SortLevel()), ty, lhs, rhs), s.SortLevel(), nil
}

// lhs returns f(pats) and its type.
func (q *eqns) lhs(pats []*kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	return kernel.App(kernel.Const(q.obj.KName, q.ls...), pats...), replace(q.r, q.xs, pats)
}

// leafProof proves f(pats) == its value at a leaf: by computation, or by
// FixEq and computation.
func (q *eqns) leafProof(pats []*kernel.Expr) (*kernel.Expr, error) {
	if q.wf {
		return q.c.fixEq(q.obj, q.ls, pats)
	}
	lhs, ty := q.lhs(pats)
	_, l, err := q.equal(ty, lhs, lhs)
	if err != nil {
		return nil, err
	}
	return kernel.App(preludeConst("Eq.Refl", l), ty, lhs), nil
}

// leafEquations states and proves the leaf equations, and the unfolding
// equation, of the members of a recursive group just added. Their values
// are the bodies, with the calls in the group as calls of the constants.
// Structural recursion proves them by computation, Eq.Refl; well-founded
// recursion by FixEq, after which they compute.
func (c *checker) leafEquations(ms []*member, wf bool) {
	for _, m := range ms {
		if m.thm {
			continue
		}
		m.di.obj.wf = wf
		q := &eqns{c: c, e: m.e, obj: m.di.obj, lps: m.lps, wf: wf, tc: c.env.NewTypeChecker(m.lps)}
		for _, p := range m.lps {
			q.ls = append(q.ls, kernel.LParam(p))
		}
		q.xs, q.r = open(m.ty, len(m.binders))
		body := headBeta(m.val, q.xs)
		for i, l := range c.leaves(q.tc, q.xs, body) {
			if err := q.leaf(i+1, l); err != nil {
				c.equationError(q.obj, fmt.Sprintf("equation %d", i+1), err)
				return
			}
		}
		if err := q.unfold(body); err != nil {
			c.equationError(q.obj, "the unfolding equation", err)
		}
	}
}

func (c *checker) equationError(obj *Object, what string, err error) {
	c.stopIfInterrupted(err)
	if strict {
		panic(err)
	}
	c.errorf(obj.Pos, "internal error: the kernel rejected %s of %s: %v", what, obj.Name, err)
}

// leaf adds f.EqN for the leaf l.
func (q *eqns) leaf(n int, l leaf) error {
	locals := make([]*kernel.Expr, len(l.locals))
	for k, x := range l.locals {
		locals[k] = kernel.NewLocal(x.Name(), kernel.BImplicit, natPattern(replace(x.Type(), l.locals[:k], locals[:k])))
	}
	pats := replaceAll(l.pats, l.locals, locals)
	for k := range pats {
		pats[k] = natPattern(pats[k])
	}
	lhs, ty := q.lhs(pats)
	eq, _, err := q.equal(ty, lhs, replace(l.value, l.locals, locals))
	if err != nil {
		return err
	}
	proof, err := q.leafProof(pats)
	if err != nil {
		return err
	}
	return q.c.addEquation(q.obj, fmt.Sprintf("Eq%d", n), q.lps, kernel.PiOver(locals, eq), kernel.LamOver(locals, proof))
}

// unfold adds f.Unfold: f(xs) == body. Its proof follows the case tree of
// the body: at each split, the motive is the equation at the case, and
// at each leaf, the equation holds as for the leaf equations.
func (q *eqns) unfold(body *kernel.Expr) error {
	proof, ok := q.unfoldProof(leaf{locals: q.xs, pats: q.xs, value: body})
	if !ok {
		q.obj.noUnfold = true // a split it cannot follow
		return nil
	}
	if proof == nil {
		return fmt.Errorf("no proof")
	}
	lhs, ty := q.lhs(q.xs)
	eq, _, err := q.equal(ty, lhs, body)
	if err != nil {
		return err
	}
	return q.c.addEquation(q.obj, "Unfold", q.lps, kernel.PiOver(q.xs, eq), kernel.LamOver(q.xs, proof))
}

// unfoldProof proves f(l.pats) == l.value. It returns false if the case
// tree has a split that it cannot follow.
func (q *eqns) unfoldProof(l leaf) (*kernel.Expr, bool) {
	t := l.value
	for {
		if t.Kind() == kernel.KLet {
			t = kernel.Instantiate(t.Body(), t.Value())
			continue
		}
		if f, args := kernel.AppArgs(t); f.Kind() == kernel.KLam && len(args) > 0 {
			t = headBeta(f, args)
			continue
		}
		break
	}
	l.value = t
	subs, at, head := q.c.splitLeaf(q.tc, l)
	isCases := isCasesApp(t)
	if subs == nil {
		if isCases {
			return q.unfoldIndexed(l)
		}
		if q.c.stuckCases(t) {
			return nil, false
		}
		p, err := q.leafProof(l.pats)
		if err != nil {
			return nil, true
		}
		return p, true
	}
	// T.CasesOn(params, motive, indices, z, minors…)(extra…), as splitLeaf
	// found it, at the head of t or below.
	f, args := kernel.AppArgs(at)
	tname := f.ConstName().Prefix()
	d, _ := q.c.env.Lookup(tname)
	ii, _ := d.Inductive()
	cd, _ := q.c.env.Lookup(f.ConstName())
	np, ni, nc := ii.NumParams, ii.NumIndices, len(ii.Ctors)
	idx := args[np+1 : np+1+ni]
	z := args[np+1+ni]
	extra := args[np+2+ni+nc:]
	if !head {
		extra = dependentLocals(l.locals, append(slices.Clone(idx), z))
	}
	from := append(append(slices.Clone(idx), z), extra...)
	// The other pattern variables must not depend on those.
	ids := map[uint64]bool{}
	for _, x := range from {
		ids[x.ID()] = true
	}
	for _, x := range l.locals {
		if !ids[x.ID()] && mentionsAny(x.Type(), ids) {
			return nil, false
		}
	}
	to := fresh(from, kernel.BDefault)
	is, y, ds := to[:ni], to[ni], to[ni+1:]
	pats := replaceAll(l.pats, from, to)
	lhs, ty := q.lhs(pats)
	goal, _, err := q.equal(ty, lhs, replace(t, from, to))
	if err != nil {
		return nil, true
	}
	motive := kernel.LamOver(append(slices.Clone(is), y), kernel.PiOver(ds, goal))
	var minors []*kernel.Expr
	for _, b := range subs {
		p, ok := q.unfoldProof(b.leaf)
		if !ok || p == nil {
			return p, ok
		}
		minors = append(minors, kernel.LamOver(append(slices.Clone(b.fields), b.extra...), p))
	}
	ls := f.Levels()
	if len(cd.LevelParams()) > len(d.LevelParams()) {
		ls = append([]*kernel.Level{kernel.LZero()}, ls[1:]...)
	}
	out := kernel.App(kernel.Const(f.ConstName(), ls...), append(append(slices.Clone(args[:np]), motive), args[np+1:np+2+ni]...)...)
	return kernel.App(kernel.App(out, minors...), extra...), true
}

// fixEq proves f(pats) == F(x, …) for a function f compiled to
// λ(xs). WellFounded.Fix(…, F, x): it is FixEq at the same arguments.
func (c *checker) fixEq(obj *Object, ls []*kernel.Level, pats []*kernel.Expr) (*kernel.Expr, error) {
	d, _ := c.env.Lookup(obj.KName)
	v := kernel.InstantiateLevelParams(d.Value(), d.LevelParams(), ls)
	fix, args := kernel.AppArgs(headBeta(v, pats))
	if fix.Kind() != kernel.KConst || fix.ConstName() != kernel.MkName(preludePath, "WellFounded", "Fix") {
		return nil, fmt.Errorf("%s is not defined by WellFounded.Fix", obj.Name)
	}
	return kernel.App(preludeConst("WellFounded.FixEq", fix.Levels()...), args...), nil
}

// unfoldIndexed proves f(l.pats) == l.value, whose value is a T.CasesOn
// that solves index equations, by a switch on the same local: the switch
// compiler generalizes the local with HEq and solves the equations
// (§5.11), and each case is proved as a leaf, after its value computes.
func (q *eqns) unfoldIndexed(l leaf) (proof *kernel.Expr, ok bool) {
	c, e := q.c, q.e
	f, args := kernel.AppArgs(l.value)
	d, found := c.env.Lookup(f.ConstName().Prefix())
	if !found || e == nil {
		return nil, false
	}
	ii, _ := d.Inductive()
	k := ii.NumParams + 1 + ii.NumIndices
	if k >= len(args) {
		return nil, false
	}
	z := args[k]
	if z.Kind() != kernel.KFVar || z.Value() != nil || !slices.Contains(l.locals, z) {
		return nil, false
	}
	lhs, ty := q.lhs(l.pats)
	goalT, _, err := q.equal(ty, lhs, l.value)
	if err != nil {
		return nil, false
	}
	saved, diags, failed := e.scope, c.diags.Len(), e.failed
	defer func() {
		e.scope = saved
		if !ok {
			c.diags.Truncate(diags)
			e.failed = failed
		}
	}()
	e.scope = nil
	for _, x := range l.locals {
		e.scope = append(e.scope, binding{name: x.Name(), fvar: x})
	}
	zty := e.instantiate(z.Type())
	_, tf, targs, _ := e.inductiveOf(syntax.NoPos, zty)
	pos := syntax.NoPos
	var term *kernel.Expr
	abort := false
	ok = e.protect(func() {
		sw := &syntax.Switch{Span: syntax.Span{From: pos, To: pos}}
		m := &matcher{e: e, sw: sw, roots: []*kernel.Expr{z}}
		idx := m.indexVars(z)
		m.famIdx = [][]*kernel.Expr{idx}
		deps := e.dependents(append([]*kernel.Expr{z}, nonNil(idx)...))
		m.caseBody = func(_ syntax.SwitchClause, _ *alt, exp *kernel.Expr) *kernel.Expr {
			exp = e.instantiate(exp)
			eq, eargs := kernel.AppArgs(exp)
			if !isPrelude(eq, "Eq") || len(eargs) != 3 {
				abort = true
				panic(bailout{})
			}
			_, pats := kernel.AppArgs(eargs[1])
			var locals []*kernel.Expr
			for _, b := range e.scope {
				if b.fvar.Value() == nil && b.fvar != z && !slices.Contains(deps, b.fvar) && !slices.Contains(locals, b.fvar) {
					locals = append(locals, b.fvar)
				}
			}
			child := leaf{locals: locals, pats: pats, value: c.reduceHead(q.tc, eargs[2])}
			p, cok := q.unfoldProof(child)
			if !cok || p == nil {
				abort = true
				panic(bailout{})
			}
			return p
		}
		for _, ctor := range ii.Ctors {
			var pats []syntax.Pattern
			for range e.fieldNames(ctor, tf, targs[:ii.NumParams]) {
				pats = append(pats, &syntax.WildPat{Span: syntax.Span{From: pos, To: pos}})
			}
			m.clause(e.ctorClause(ctor, pats, pos), []*kernel.Expr{z}, deps, goalT)
		}
		t := m.compile(state{cols: []*kernel.Expr{z}, rows: m.rows, deps: deps, goal: goalT, ex: map[*kernel.Expr]example{}})
		if m.failed {
			panic(bailout{})
		}
		term = e.instantiate(headBeta(t, deps))
	})
	if !ok || abort || c.diags.Len() > diags {
		ok = false
		return nil, false
	}
	return term, true
}
