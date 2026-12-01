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
	if err := c.env.AddTheorem(kn, lps, ty, val); err != nil {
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
		if t := e.namespace(x.X); t != nil {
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
func (c *checker) leaves(xs []*kernel.Expr, body *kernel.Expr) []leaf {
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
		subs := c.splitLeaf(l)
		if f, _ := kernel.AppArgs(t); subs == nil && f.Kind() == kernel.KConst && f.ConstName().Last() == "CasesOn" {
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

// splitLeaf splits l at its value T.CasesOn(params, motive, indices, z,
// minors…)(extra…), where z and the indices are distinct pattern
// variables and the extra arguments are locals, into one leaf per
// constructor. It returns nil for other values.
func (c *checker) splitLeaf(l leaf) []branch {
	f, args := kernel.AppArgs(l.value)
	if f.Kind() != kernel.KConst || f.ConstName().Last() != "CasesOn" {
		return nil
	}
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
	for _, x := range extra {
		if x.Kind() != kernel.KFVar {
			return nil // index equations: the leaf stays whole
		}
		if !slices.Contains(l.locals, x) {
			return nil
		}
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
		body := replace(headBeta(minor, append(slices.Clone(fields), extra...)), src, dst)
		out = append(out, branch{leaf{locals: locals, pats: replaceAll(l.pats, src, dst), value: body}, fields, replaceAll(extra, src, dst)})
	}
	return out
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
		q := &eqns{c: c, obj: m.di.obj, lps: m.lps, wf: wf, tc: c.env.NewTypeChecker(m.lps)}
		for _, p := range m.lps {
			q.ls = append(q.ls, kernel.LParam(p))
		}
		q.xs, q.r = open(m.ty, len(m.binders))
		body := headBeta(m.val, q.xs)
		for i, l := range c.leaves(q.xs, body) {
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
	subs := q.c.splitLeaf(l)
	f, args := kernel.AppArgs(t)
	isCases := f.Kind() == kernel.KConst && f.ConstName().Last() == "CasesOn"
	if subs == nil {
		if isCases || q.c.stuckCases(t) {
			return nil, false
		}
		p, err := q.leafProof(l.pats)
		if err != nil {
			return nil, true
		}
		return p, true
	}
	// T.CasesOn(params, motive, indices, z, minors…)(extra…), as splitLeaf
	// found it.
	tname := f.ConstName().Prefix()
	d, _ := q.c.env.Lookup(tname)
	ii, _ := d.Inductive()
	cd, _ := q.c.env.Lookup(f.ConstName())
	np, ni, nc := ii.NumParams, ii.NumIndices, len(ii.Ctors)
	idx := args[np+1 : np+1+ni]
	z := args[np+1+ni]
	extra := args[np+2+ni+nc:]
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
