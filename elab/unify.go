package elab

import (
	"math/big"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

var bigOne = big.NewInt(1)

func natName(s string) kernel.Name { return kernel.MkName(preludePath, "Nat", s) }

// Unification: definitional equality up to assigning metavariables.

// constraint is a unification problem postponed until more is known.
type constraint struct {
	pos  syntax.Pos
	a, b *kernel.Expr
	l, m *kernel.Level // a level problem, if a is nil
}

// unify reports whether a and b can be made definitionally equal by
// assigning metavariables. On failure, nothing is assigned. Problems it
// cannot decide yet are postponed; pos is where they are reported if
// they fail later.
func (e *elab) unify(pos syntax.Pos, a, b *kernel.Expr) bool {
	mk := e.mark()
	u := unifier{e: e, pos: pos}
	if !u.unify(e.instantiate(a), e.instantiate(b)) {
		e.undo(mk)
		return false
	}
	e.wakeUp()
	return true
}

// unifyLevels is unify for levels.
func (e *elab) unifyLevels(pos syntax.Pos, a, b *kernel.Level) bool {
	mk := e.mark()
	u := unifier{e: e, pos: pos}
	if !u.level(a, b) {
		e.undo(mk)
		return false
	}
	e.wakeUp()
	return true
}

// wakeUp retries the postponed problems while assignments make progress.
// A problem that fails now is reported.
func (e *elab) wakeUp() {
	for {
		e.c.poll()
		n := len(e.mctx.trail)
		if len(e.mctx.postponed) == 0 {
			return
		}
		e.retry(false)
		if len(e.mctx.trail) == n {
			return
		}
	}
}

// retry runs the postponed problems again. With approx, a problem that
// would be postponed again is approximated first-order instead.
func (e *elab) retry(approx bool) {
	cs := e.mctx.postponed
	e.mctx.postponed = nil
	for _, c := range cs {
		u := unifier{e: e, pos: c.pos, approx: approx}
		var ok bool
		if c.a != nil {
			ok = u.unify(e.instantiate(c.a), e.instantiate(c.b))
		} else {
			ok = u.level(c.l, c.m)
		}
		if !ok {
			e.unsolvable(c)
		}
	}
}

// solvePostponed settles the postponed problems at the end of a
// declaration, approximating where needed. What is left is an error.
func (e *elab) solvePostponed() {
	e.wakeUp()
	for len(e.mctx.postponed) > 0 {
		e.c.poll()
		n := len(e.mctx.trail)
		e.retry(true)
		e.wakeUp()
		if len(e.mctx.trail) == n {
			break
		}
	}
	if len(e.mctx.postponed) > 0 {
		c := e.mctx.postponed[0]
		d := e.c.errorf(c.pos, "cannot solve the constraint")
		e.constraintNotes(d, c)
		e.failDiag(d)
	}
}

func (e *elab) unsolvable(c constraint) {
	d := e.c.errorf(c.pos, "type mismatch")
	e.constraintNotes(d, c)
	e.failDiag(d)
}

func (e *elab) constraintNotes(d *diag.Diagnostic, c constraint) {
	if c.a != nil {
		d.Notef(c.pos, "%s", e.str(e.instantiate(c.a)))
		d.Notef(c.pos, "=?= %s", e.str(e.instantiate(c.b)))
		return
	}
	d.Notef(c.pos, "%s", e.c.printer.Level(e.instLevel(c.l)))
	d.Notef(c.pos, "=?= %s", e.c.printer.Level(e.instLevel(c.m)))
}

// unifier is one unification problem in progress.
type unifier struct {
	e         *elab
	pos       syntax.Pos
	approx    bool // approximate instead of postponing
	reducible bool // unfold only class members at known instances
}

func (u *unifier) postpone(a, b *kernel.Expr) bool {
	u.e.mctx.postponed = append(u.e.mctx.postponed, constraint{pos: u.pos, a: a, b: b})
	return true
}

// try runs f, and undoes its assignments if it fails.
func (u *unifier) try(f func() bool) bool {
	mk := u.e.mark()
	if f() {
		return true
	}
	u.e.undo(mk)
	return false
}

// headInst instantiates t if its head is an assigned metavariable.
func (u *unifier) headInst(t *kernel.Expr) *kernel.Expr {
	f, _ := kernel.AppArgs(t)
	if m := u.e.metaOf(f); m != nil && u.e.metaValue(m) != nil {
		return u.e.instantiate(t)
	}
	return t
}

// flex returns the unassigned metavariable at the head of t, or nil.
func (u *unifier) flex(t *kernel.Expr) *meta {
	f, _ := kernel.AppArgs(t)
	if m := u.e.metaOf(f); m != nil && u.e.metaValue(m) == nil && !m.goal && m.dbody == nil {
		return m
	}
	return nil
}

func (u *unifier) whnfCore(t *kernel.Expr) *kernel.Expr {
	r, err := u.e.tc.WHNFCore(u.e.instantiate(t))
	if err != nil {
		u.e.kernelError(u.pos, err)
	}
	return r
}

func (u *unifier) unfold(t *kernel.Expr) *kernel.Expr {
	r, err := u.e.tc.Unfold(t)
	if err != nil {
		u.e.kernelError(u.pos, err)
	}
	return r
}

func (u *unifier) unify(a, b *kernel.Expr) bool {
	if a == b || kernel.Equal(a, b) {
		return true
	}
	a, b = u.headInst(a), u.headInst(b)
	if !u.e.hasMeta(a) && !u.e.hasMeta(b) {
		return u.e.isDefEq(u.pos, a, b)
	}
	if ok, done := u.flexCase(a, b); done {
		return ok
	}
	if ok, done := u.natOffset(a, b); done {
		return ok
	}
	a2, b2 := u.whnfCore(a), u.whnfCore(b)
	if a2 != a || b2 != b {
		return u.unify(a2, b2)
	}
	if ok, done := u.structural(a, b); done {
		return ok
	}
	return u.lazyDelta(a, b)
}

// flexCase handles a metavariable at the head of a or b.
func (u *unifier) flexCase(a, b *kernel.Expr) (ok, done bool) {
	ma, mb := u.flex(a), u.flex(b)
	if ma == nil && mb == nil {
		return false, false
	}
	if ma != nil && mb == ma {
		// ?m(xs) =?= ?m(ys): the same arguments, or later.
		_, xs := kernel.AppArgs(a)
		_, ys := kernel.AppArgs(b)
		if len(xs) == len(ys) && u.try(func() bool { return u.args(xs, ys) }) {
			return true, true
		}
		return u.postpone(a, b), true
	}
	// Assign the side that is a pattern; prefer the later metavariable,
	// whose context is usually the larger.
	first, second := a, b
	if ma == nil || (mb != nil && u.isPattern(b) && u.e.newer(mb, ma)) {
		first, second = b, a
	}
	if u.isPattern(first) {
		if u.try(func() bool { return u.assignPattern(first, second) }) {
			return true, true
		}
		// It fails for good unless reduction may still change second.
		if u.flex(second) == nil && !u.stuck(second) {
			return false, true
		}
	}
	if u.isPattern(second) && u.flex(second) != nil {
		if u.try(func() bool { return u.assignPattern(second, first) }) {
			return true, true
		}
	}
	// Not a pattern, or the other side may still change.
	if u.approx {
		return u.approximate(a, b), true
	}
	if u.flex(a) != nil && u.flex(b) == nil {
		if b2 := u.whnfCore(b); b2 != b {
			return u.unify(a, b2), true
		}
	}
	if u.flex(b) != nil && u.flex(a) == nil {
		if a2 := u.whnfCore(a); a2 != a {
			return u.unify(a2, b), true
		}
	}
	return u.postpone(a, b), true
}

func (e *elab) newer(m, n *meta) bool { return m.fvar.ID() > n.fvar.ID() }

// approximate solves ?m(as) =?= f(bs), outside the pattern fragment,
// first-order: ?m(a1..an) =?= g(b1..bk) by ?m(a1..a(n-j)) =?= g(..)
// and the trailing arguments pairwise.
func (u *unifier) approximate(a, b *kernel.Expr) bool {
	if u.flex(a) == nil {
		a, b = b, a
	}
	fa, as := kernel.AppArgs(a)
	fb, bs := kernel.AppArgs(b)
	if len(bs) < len(as) {
		return false
	}
	k := len(bs) - len(as)
	return u.try(func() bool {
		return u.unify(fa, kernel.App(fb, bs[:k]...)) && u.args(as, bs[k:])
	})
}

// isPattern reports whether t is ?m applied to distinct locals.
func (u *unifier) isPattern(t *kernel.Expr) bool {
	if u.flex(t) == nil {
		return false
	}
	_, args := kernel.AppArgs(t)
	seen := map[uint64]bool{}
	for _, x := range args {
		if x.Kind() != kernel.KFVar || u.e.metaOf(x) != nil || seen[x.ID()] {
			return false
		}
		seen[x.ID()] = true
	}
	return true
}

// assignPattern solves ?m(xs) =?= t by ?m := λxs. t.
func (u *unifier) assignPattern(p, t *kernel.Expr) bool {
	e := u.e
	f, xs := kernel.AppArgs(p)
	m := e.metaOf(f)
	t = e.instantiate(t)
	allowed := map[uint64]bool{}
	for _, y := range m.ctx {
		allowed[y.ID()] = true
	}
	for _, x := range xs {
		allowed[x.ID()] = true
	}
	for _, x := range e.c.groupLocals {
		allowed[x.ID()] = true
	}
	t, ok := u.checkAssignment(m, t, allowed)
	if !ok {
		return false
	}
	// Abstract xs, through fresh locals without values.
	var olds, news, params []*kernel.Expr
	subst := func(t *kernel.Expr) *kernel.Expr {
		if len(olds) == 0 {
			return t
		}
		return kernel.Instantiate(kernel.Abstract(t, olds...), news...)
	}
	for _, x := range xs {
		q := kernel.NewLocal(x.Name(), kernel.BDefault, subst(e.instantiate(x.Type())))
		olds, news, params = append(olds, x), append(news, q), append(params, q)
	}
	val := kernel.LamOver(params, subst(t))
	ty := e.inferType(u.pos, val)
	if !u.unify(e.instantiate(m.fvar.Type()), ty) {
		return false
	}
	e.assign(m, val)
	return true
}

// checkAssignment checks that t can be the value of m: m does not occur
// in it, and its locals are allowed. It replaces let-bound locals that
// are not allowed by their values, and restricts the contexts of other
// metavariables to allowed locals.
func (u *unifier) checkAssignment(m *meta, t *kernel.Expr, allowed map[uint64]bool) (*kernel.Expr, bool) {
	e := u.e
	for range 100 {
		bad := false
		var lets, letVals []*kernel.Expr
		forEachExpr(t, func(x *kernel.Expr) bool {
			if bad || !x.HasFVar() {
				return false
			}
			if x.Kind() != kernel.KFVar {
				return true
			}
			if n := e.metaOf(x); n != nil {
				if n == m {
					bad = true // occurs check
				} else if !u.restrict(n, allowed) {
					bad = true
				}
				return false
			}
			if !allowed[x.ID()] {
				if x.Value() == nil {
					bad = true
				} else {
					lets, letVals = append(lets, x), append(letVals, x.Value())
				}
			}
			return false
		})
		if bad {
			return nil, false
		}
		t = e.instantiate(t)
		if len(lets) == 0 {
			return t, true
		}
		t = kernel.Instantiate(kernel.Abstract(t, lets...), letVals...)
	}
	return nil, false
}

// restrict makes the context of n allowed, by assigning it a fresh
// metavariable with the allowed part of its context, if its type allows.
func (u *unifier) restrict(n *meta, allowed map[uint64]bool) bool {
	var ctx []*kernel.Expr
	for _, y := range n.ctx {
		if allowed[y.ID()] {
			ctx = append(ctx, y)
		}
	}
	if len(ctx) == len(n.ctx) {
		return true
	}
	if n.goal || n.dbody != nil {
		return false
	}
	keep := map[uint64]bool{}
	for _, y := range ctx {
		keep[y.ID()] = true
	}
	ok := true
	ty := u.e.instantiate(n.fvar.Type())
	forEachExpr(ty, func(x *kernel.Expr) bool {
		if x.Kind() == kernel.KFVar && u.e.metaOf(x) == nil && !keep[x.ID()] {
			if _, group := u.groupLocal(x); !group {
				ok = false
			}
		}
		return ok && x.HasFVar()
	})
	if !ok {
		return false
	}
	r := u.e.addMeta(ty, ctx, n.pos, n.fvar.Name()[1:], n.what)
	u.e.assign(n, r)
	return true
}

func (u *unifier) groupLocal(x *kernel.Expr) (*kernel.Expr, bool) {
	for _, g := range u.e.c.groupLocals {
		if g.ID() == x.ID() {
			return g, true
		}
	}
	return nil, false
}

func (u *unifier) args(xs, ys []*kernel.Expr) bool {
	if len(xs) != len(ys) {
		return false
	}
	for i := range xs {
		if !u.unify(xs[i], ys[i]) {
			return false
		}
	}
	return true
}

func (u *unifier) levels(ls, ms []*kernel.Level) bool {
	if len(ls) != len(ms) {
		return false
	}
	for i := range ls {
		if !u.level(ls[i], ms[i]) {
			return false
		}
	}
	return true
}

// structural compares terms in weak head normal form without δ by their
// shape. It is done if the shapes decide.
func (u *unifier) structural(a, b *kernel.Expr) (ok, done bool) {
	switch {
	case a.Kind() == kernel.KSort && b.Kind() == kernel.KSort:
		return u.level(a.SortLevel(), b.SortLevel()), true
	case a.Kind() == kernel.KPi && b.Kind() == kernel.KPi,
		a.Kind() == kernel.KLam && b.Kind() == kernel.KLam:
		if !u.unify(a.Type(), b.Type()) {
			return false, true
		}
		x := kernel.NewLocal(a.Name(), a.Info(), u.e.instantiate(a.Type()))
		return u.unify(kernel.Instantiate(a.Body(), x), kernel.Instantiate(b.Body(), x)), true
	case a.Kind() == kernel.KLam || b.Kind() == kernel.KLam:
		// η: λx. t =?= s as t =?= s(x).
		if b.Kind() == kernel.KLam {
			a, b = b, a
		}
		x := kernel.NewLocal(a.Name(), a.Info(), u.e.instantiate(a.Type()))
		return u.unify(kernel.Instantiate(a.Body(), x), kernel.App(b, x)), true
	case a.Kind() == kernel.KNatLit || b.Kind() == kernel.KNatLit:
		if b.Kind() == kernel.KNatLit {
			a, b = b, a
		}
		n := a.Nat()
		f, args := kernel.AppArgs(b)
		if f.Kind() == kernel.KConst && f.ConstName() == natName("Succ") && len(args) == 1 && n.Sign() > 0 {
			return u.unify(kernel.NatLit(n.Sub(n, bigOne)), args[0]), true
		}
		if b.Kind() == kernel.KConst && b.ConstName() == natName("Zero") {
			return n.Sign() == 0, true
		}
	}
	// The same rigid head: try the arguments first.
	fa, as := kernel.AppArgs(a)
	fb, bs := kernel.AppArgs(b)
	if len(as) == len(bs) && sameHead(fa, fb) {
		if u.try(func() bool {
			if fa.Kind() == kernel.KConst && !u.levels(fa.Levels(), fb.Levels()) {
				return false
			}
			if fa.Kind() == kernel.KProj && !u.unify(fa.Arg(), fb.Arg()) {
				return false
			}
			return u.args(as, bs)
		}) {
			return true, true
		}
	}
	return false, false
}

func sameHead(f, g *kernel.Expr) bool {
	if f.Kind() != g.Kind() {
		return false
	}
	switch f.Kind() {
	case kernel.KConst:
		return f.ConstName() == g.ConstName()
	case kernel.KFVar:
		return f.ID() == g.ID()
	case kernel.KProj:
		return f.ConstName() == g.ConstName() && f.Index() == g.Index()
	}
	return false
}

// height returns the height of the definition at the head of t, or -1.
func (u *unifier) height(t *kernel.Expr) int {
	f, _ := kernel.AppArgs(t)
	if f.Kind() != kernel.KConst {
		return -1
	}
	d, ok := u.e.c.env.Lookup(f.ConstName())
	if !ok || d.Kind() != kernel.DDef {
		return -1
	}
	return d.Height()
}

// lazyDelta unfolds the side with the higher definition first, as the
// kernel does, and then tries η for structures, proof irrelevance, and
// postponement.
func (u *unifier) lazyDelta(a, b *kernel.Expr) bool {
	if u.reducible {
		return u.reducibleDelta(a, b)
	}
	ha, hb := u.height(a), u.height(b)
	var a2, b2 *kernel.Expr
	switch {
	case ha > hb:
		a2 = u.unfold(a)
	case hb > ha:
		b2 = u.unfold(b)
	}
	if a2 == nil && b2 == nil {
		// The same height, or literal arithmetic: unfold both.
		a2, b2 = u.unfold(a), u.unfold(b)
	}
	if a2 != nil || b2 != nil {
		if a2 == nil {
			a2 = a
		}
		if b2 == nil {
			b2 = b
		}
		return u.unify(a2, b2)
	}
	if ok, done := u.etaStruct(a, b); done {
		return ok
	}
	if ok, done := u.etaStruct(b, a); done {
		return ok
	}
	if u.proofIrrel(a, b) {
		return true
	}
	if u.stuck(a) || u.stuck(b) {
		if u.approx {
			return false
		}
		return u.postpone(a, b)
	}
	return false
}

// reducibleDelta is lazyDelta for matching: definitions do not unfold,
// except class members at known instances, and nothing is postponed.
func (u *unifier) reducibleDelta(a, b *kernel.Expr) bool {
	if a2 := u.e.unfoldMember(a); a2 != nil {
		return u.unify(a2, b)
	}
	if b2 := u.e.unfoldMember(b); b2 != nil {
		return u.unify(a, b2)
	}
	if b2 := u.equationStep(b); b2 != nil {
		return u.unify(a, b2)
	}
	if a2 := u.equationStep(a); a2 != nil {
		return u.unify(a2, b)
	}
	if ok, done := u.etaStruct(a, b); done {
		return ok
	}
	if ok, done := u.etaStruct(b, a); done {
		return ok
	}
	return u.proofIrrel(a, b)
}

// equationStep unfolds t, a term without metavariables, by one leaf
// equation of a structurally recursive function, if its arguments select
// one (§7.4): the result is the equation's right side, which is t by
// computation. Otherwise nil.
func (u *unifier) equationStep(t *kernel.Expr) *kernel.Expr {
	f, _ := kernel.AppArgs(t)
	if f.Kind() != kernel.KConst || u.e.hasMeta(t) {
		return nil // a pattern is not unfolded: that would choose a case
	}
	obj := u.e.c.object(f.ConstName())
	if obj == nil || obj.Kind != ObjFunc || !obj.recursive || obj.wf || u.e.eqStep {
		return nil
	}
	u.e.eqStep = true
	defer func() { u.e.eqStep = false }()
	for _, eq := range u.e.unfoldEquations(obj) {
		if eq.Name == "Unfold" {
			continue
		}
		d, ok := u.e.c.env.Lookup(eq.KName)
		if !ok {
			continue
		}
		mk := u.e.mark()
		ctx := u.e.matchContext(t)
		var ls []*kernel.Level
		for range d.LevelParams() {
			ls = append(ls, u.e.newLevelMeta(u.pos, "u", "a universe level of "+eq.Name))
		}
		ty := kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), ls)
		for ty.Kind() == kernel.KPi {
			ty = kernel.Instantiate(ty.Body(), u.e.addMeta(ty.Type(), ctx, u.pos, ty.Name(), "the argument "+ty.Name()+" of "+eq.Name))
		}
		_, args := kernel.AppArgs(ty)
		if len(args) == 3 && selects(u.e, args[1]) && u.e.match(u.pos, args[1], t) {
			return u.e.instantiate(args[2])
		}
		u.e.undo(mk)
	}
	return nil
}

// matchContext returns the context for metavariables that match t: the
// scope, and the free variables of t outside it.
func (e *elab) matchContext(t *kernel.Expr) []*kernel.Expr {
	var ctx []*kernel.Expr
	in := map[uint64]bool{}
	for _, b := range e.scope {
		ctx = append(ctx, b.fvar)
		in[b.fvar.ID()] = true
	}
	forEachExpr(t, func(x *kernel.Expr) bool {
		if x.Kind() == kernel.KFVar && e.metaOf(x) == nil && !in[x.ID()] {
			in[x.ID()] = true
			ctx = append(ctx, x)
		}
		return true
	})
	return ctx
}

// selects reports whether some argument of an equation's left side is a
// pattern other than a variable: a constructor or a literal.
func selects(e *elab, lhs *kernel.Expr) bool {
	_, args := kernel.AppArgs(lhs)
	for _, a := range args {
		if f, _ := kernel.AppArgs(a); e.metaOf(f) == nil {
			return true
		}
	}
	return false
}

// etaStruct handles S.Mk(ps, fs) =?= t for a structure S, as fs =?= t.i.
func (u *unifier) etaStruct(a, b *kernel.Expr) (ok, done bool) {
	f, args := kernel.AppArgs(a)
	if f.Kind() != kernel.KConst {
		return false, false
	}
	d, found := u.e.c.env.Lookup(f.ConstName())
	if !found {
		return false, false
	}
	ci, isCtor := d.Ctor()
	if !isCtor || len(args) != ci.NumParams+ci.NumFields {
		return false, false
	}
	id, _ := u.e.c.env.Lookup(ci.Induct)
	ii, _ := id.Inductive()
	if !ii.IsStruct {
		return false, false
	}
	if !u.unify(u.e.inferType(u.pos, a), u.e.inferType(u.pos, b)) {
		return false, true
	}
	for i := range ci.NumFields {
		if !u.unify(args[ci.NumParams+i], kernel.Proj(ci.Induct, i, b)) {
			return false, true
		}
	}
	return true, true
}

// proofIrrel reports whether a and b are proofs of the same proposition.
func (u *unifier) proofIrrel(a, b *kernel.Expr) bool {
	ta := u.e.inferType(u.pos, a)
	s := u.whnfFull(u.e.inferType(u.pos, ta))
	if s.Kind() != kernel.KSort || !kernel.LevelEquiv(u.e.instLevel(s.SortLevel()), kernel.LZero()) {
		return false
	}
	return u.try(func() bool { return u.unify(ta, u.e.inferType(u.pos, b)) })
}

func (u *unifier) whnfFull(t *kernel.Expr) *kernel.Expr { return u.e.whnf(u.pos, t) }

// stuck reports whether the reduction of t waits for a metavariable: an
// eliminator or projection whose major premise has one at its head.
func (u *unifier) stuck(t *kernel.Expr) bool {
	t = u.whnfFull(t)
	if u.flex(t) != nil {
		return true
	}
	if t.Kind() == kernel.KProj {
		return u.stuck(t.Arg())
	}
	f, args := kernel.AppArgs(t)
	if f.Kind() != kernel.KConst {
		return false
	}
	d, ok := u.e.c.env.Lookup(f.ConstName())
	if !ok {
		return false
	}
	if ri, isRec := d.Rec(); isRec && ri.Major < len(args) {
		return u.stuck(args[ri.Major])
	}
	// Literal arithmetic waits for its operands.
	if n := f.ConstName(); n.Pkg() == preludePath && len(n.Parts()) == 2 && n.Parts()[0] == "Nat" && len(args) == 2 {
		return u.stuck(args[0]) || u.stuck(args[1])
	}
	return false
}

// level unifies two levels.
func (u *unifier) level(l, m *kernel.Level) bool {
	e := u.e
	l, m = e.instLevel(l), e.instLevel(m)
	if kernel.LevelEquiv(l, m) {
		return true
	}
	// Strip a common successor.
	lb, lk := l.Offset()
	mb, mk := m.Offset()
	c := min(lk, mk)
	l, m = succN(lb, lk-c), succN(mb, mk-c)
	// Of two metavariables, assign the newer one.
	if a, b := e.levelMetaOf(l), e.levelMetaOf(m); a != nil && b != nil && a.val == nil && b.val == nil && a.id < b.id {
		l, m = m, l
	}
	if ok, done := u.assignLevel(l, m); done {
		return ok
	}
	if ok, done := u.assignLevel(m, l); done {
		return ok
	}
	if u.hasLevelMeta(l) || u.hasLevelMeta(m) {
		if u.approx {
			return false
		}
		e.mctx.postponed = append(e.mctx.postponed, constraint{pos: u.pos, l: l, m: m})
		return true
	}
	return false
}

// assignLevel solves ?u + k =?= m, with no common successor.
func (u *unifier) assignLevel(l, m *kernel.Level) (ok, done bool) {
	base, k := l.Offset()
	lm := u.e.levelMetaOf(base)
	if lm == nil || lm.val != nil {
		return false, false
	}
	if k > 0 {
		if m = levelSub(m, k); m == nil {
			return false, false
		}
	}
	for _, p := range levelParamsOf(m, nil) {
		if p == lm.name {
			// ?u =?= max(?u, v) has solutions, but not by assignment.
			return false, false
		}
	}
	u.e.assignLevel(lm, m)
	return true, true
}

func (u *unifier) hasLevelMeta(l *kernel.Level) bool {
	for _, p := range levelParamsOf(l, nil) {
		if m := u.e.mctx.lmetas[p]; m != nil && m.val == nil {
			return true
		}
	}
	return false
}

// levelSub returns l - k, if every branch of l is at least k, or nil.
func levelSub(l *kernel.Level, k int) *kernel.Level {
	base, n := l.Offset()
	if n >= k {
		return succN(base, n-k)
	}
	if base.Kind() != kernel.LevelMax {
		return nil
	}
	a, b := base.Args()
	a, b = levelSub(succN(a, n), k), levelSub(succN(b, n), k)
	if a == nil || b == nil {
		return nil
	}
	return kernel.LMax(a, b)
}

// natView views t as base + k on Nat: Nat.Succ and n + k with a numeral
// k count in k, and a numeral is base nil. ok is false if k is 0.
func natView(t *kernel.Expr) (base *kernel.Expr, k uint64, ok bool) {
	for {
		if t.Kind() == kernel.KNatLit && t.Nat().IsUint64() {
			return nil, k + t.Nat().Uint64(), true
		}
		f, args := kernel.AppArgs(t)
		switch {
		case isPrelude(f, "Nat.Succ") && len(args) == 1:
			t, k = args[0], k+1
		case isPrelude(f, "Nat.Add") && len(args) == 2 && args[1].Kind() == kernel.KNatLit && args[1].Nat().IsUint64():
			t, k = args[0], k+args[1].Nat().Uint64()
		default:
			return t, k, k > 0
		}
	}
}

// natOffset solves a + j =?= b + k on Nat by cancelling the smaller
// offset, so that ?n + 1 =?= Nat.Succ(m) assigns ?n := m.
func (u *unifier) natOffset(a, b *kernel.Expr) (ok, done bool) {
	ba, ka, oka := natView(a)
	bb, kb, okb := natView(b)
	if !oka || !okb {
		return false, false
	}
	m := min(ka, kb)
	rebuild := func(base *kernel.Expr, k uint64) *kernel.Expr {
		switch {
		case base == nil:
			return kernel.NatLitU(k)
		case k == 0:
			return base
		}
		return kernel.App(preludeConst("Nat.Add"), base, kernel.NatLitU(k))
	}
	if ba != nil && bb != nil || ka == kb {
		return u.unify(rebuild(ba, ka-m), rebuild(bb, kb-m)), true
	}
	// A numeral against base + k: the base is the difference.
	if ba == nil && ka >= kb {
		return u.unify(kernel.NatLitU(ka-kb), bb), true
	}
	if bb == nil && kb >= ka {
		return u.unify(ba, kernel.NatLitU(kb-ka)), true
	}
	return false, true
}
