package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// argGroup is a bracket or parenthesized argument list of an application.
type argGroup struct {
	pos     syntax.Pos
	bracket []*syntax.TypeArg // for f[…]
	paren   []syntax.Expr     // for f(…)
	isParen bool
}

// spine splits nested calls and bracket lists into the head and the
// argument lists, outermost last.
func spine(x syntax.Expr) (syntax.Expr, []argGroup) {
	var groups []argGroup
	for {
		switch y := x.(type) {
		case *syntax.Call:
			groups = append(groups, argGroup{pos: y.Lparen, paren: y.Args, isParen: true})
			x = y.Fun
			continue
		case *syntax.Bracket:
			groups = append(groups, argGroup{pos: y.Lbrack, bracket: y.Args})
			x = y.X
			continue
		}
		break
	}
	for i, j := 0, len(groups)-1; i < j; i, j = i+1, j-1 {
		groups[i], groups[j] = groups[j], groups[i]
	}
	return x, groups
}

// apply applies f to arg, reducing at once if f is a function literal,
// as an unfolded alias is.
func apply(f, arg *kernel.Expr) *kernel.Expr {
	if f.Kind() == kernel.KLam {
		return kernel.Instantiate(f.Body(), arg)
	}
	return kernel.App(f, arg)
}

// head is the elaborated head of an application.
type head struct {
	term, ty *kernel.Expr
	obj      *Object  // for a constant
	lparams  []string // the constant's level parameters

	recv, recvTy *kernel.Expr // the receiver of a method call, and its type
}

// app elaborates a name, a selector, or an application (§5.6). Omitted
// implicit arguments and levels become metavariables.
func (e *elab) app(x syntax.Expr, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	if c, ok := x.(*syntax.Call); ok && e.isDecide(c) {
		return e.decide(c)
	}
	// Propagating the expected type may guess wrong, first-order, as
	// isEven(?k) =?= isEven(n + 2) when an argument then needs ?k := n:
	// on an error, the application is elaborated again without it.
	if expected != nil && e.retries < maxAppRetries {
		mk, n, failed, pending := e.mark(), e.c.diags.Len(), e.failed, slices.Clone(e.pending)
		probs := slices.Clone(e.instProblems)
		errs := e.c.diags.ErrorCount()
		var t, ty *kernel.Expr
		if e.protect(func() { t, ty = e.app1(x, expected, true) }) && e.c.diags.ErrorCount() == errs {
			return t, ty
		}
		e.retries++
		e.undo(mk)
		e.c.diags.Truncate(n)
		e.failed = failed
		e.pending = pending // resume may have deleted, and cleared, entries
		e.instProblems = probs
	}
	return e.app1(x, expected, false)
}

// maxAppRetries bounds the applications elaborated again, per
// declaration.
const maxAppRetries = 64

func (e *elab) app1(x syntax.Expr, expected *kernel.Expr, prop bool) (*kernel.Expr, *kernel.Expr) {
	hx, groups := spine(x)
	bracketFirst := len(groups) > 0 && !groups[0].isParen
	if e.waitsForType(hx, bracketFirst, expected) {
		return e.postpone(x, expected)
	}
	h := e.head(hx, expected, bracketFirst)
	if len(h.lparams) > 0 {
		// Keyed level arguments come in the first bracket list.
		given := make([]*kernel.Level, len(h.lparams))
		if bracketFirst {
			groups[0].bracket = e.levelArgs(h, groups[0].bracket, given)
			if groups[0].bracket == nil {
				groups = groups[1:]
			}
		}
		levels := make([]*kernel.Level, len(h.lparams))
		for i, p := range h.lparams {
			levels[i] = given[i]
			if levels[i] == nil {
				levels[i] = e.newLevelMeta(hx.Pos(), p, "universe level "+p+" of "+h.obj.Name)
				e.levelMetaOf(levels[i]).hint = h.obj.Name + "[" + p + ": …]"
			}
		}
		if h.obj.Kind == ObjAlias {
			h.term = kernel.InstantiateLevelParams(h.term, h.lparams, levels)
		} else {
			h.term = kernel.Const(h.obj.KName, levels...)
		}
		h.ty = kernel.InstantiateLevelParams(h.ty, h.lparams, levels)
	}
	f, fty := h.term, h.ty
	if h.recv != nil {
		// x.f(…) is T.f(x, …): x is the first explicit argument. A
		// bracket list right after x.f gives implicit arguments before it.
		if len(groups) > 0 && !groups[0].isParen {
			f, fty = e.bracketArgs(hx, groups[0], f, fty)
			groups = groups[1:]
		}
		f, fty = e.implicitArgs(hx, f, fty, nil)
		pi := e.whnf(hx.Pos(), fty)
		if pi.Kind() != kernel.KPi || !e.unify(hx.Pos(), h.recvTy, pi.Type()) {
			e.fail(hx.Pos(), "%s is not a method of %s", h.obj.Name, e.str(h.recvTy))
		}
		f, fty = apply(f, h.recv), kernel.Instantiate(pi.Body(), h.recv)
	}
	if h.recv == nil {
		// T[args](e) is a conversion too, when T[args] is a type (§5.6).
		for len(groups) > 1 && !groups[0].isParen {
			f, fty = e.bracketArgs(hx, groups[0], f, fty)
			groups = groups[1:]
		}
	}
	if len(groups) > 0 && groups[0].isParen && h.recv == nil {
		if r, rty, ok := e.conversion(hx, f, fty, groups[0]); ok {
			if len(groups) > 1 {
				e.fail(groups[1].pos, "a conversion takes one argument")
			}
			return r, rty
		}
	}
	// The number of explicit arguments, for propagating the expected type.
	nargs := 0
	for _, g := range groups {
		if !g.isParen || hasEllipsis(g.paren) {
			nargs = -1 // bracket lists after arguments, or ...: do not propagate
		} else if nargs >= 0 {
			nargs += len(g.paren)
		}
	}
	var holes []hole
	// Numerals whose type is not known yet wait for the other arguments.
	type deferred struct {
		a     syntax.Expr
		m, ty *kernel.Expr
	}
	var later []deferred
	for _, g := range groups {
		if !g.isParen {
			f, fty = e.bracketArgs(hx, g, f, fty)
			continue
		}
		for _, a := range g.paren {
			f, fty = e.implicitArgs(hx, f, fty, nil)
			if nargs > 0 && prop {
				e.propagate(hx.Pos(), fty, nargs, expected)
				nargs = 0
			}
			if el, ok := a.(*syntax.Ellipsis); ok {
				f, fty = e.restArgs(hx, h, el, f, fty, &holes)
				continue
			}
			pi := e.whnf(a.Pos(), fty)
			if pi.Kind() != kernel.KPi {
				e.fail(a.Pos(), "too many arguments: %s is not a function", e.str(f))
			}
			var arg *kernel.Expr
			if _, ok := a.(*syntax.IntLit); ok && e.isMetaHead(a.Pos(), pi.Type()) {
				arg = e.newMeta(pi.Type(), a.Pos(), "_", "the value")
				later = append(later, deferred{a, arg, pi.Type()})
			} else {
				arg = e.check(a, pi.Type())
			}
			f, fty = apply(f, arg), kernel.Instantiate(pi.Body(), arg)
		}
	}
	if len(later) > 0 {
		f, fty = e.implicitArgs(hx, f, fty, expected)
		if expected != nil {
			e.unify(hx.Pos(), fty, expected) // a failure is reported by the caller
		}
		for _, d := range later {
			if !e.unify(d.a.Pos(), d.m, e.check(d.a, e.instantiate(d.ty))) {
				e.fail(d.a.Pos(), "internal error: cannot assign a numeral argument")
			}
		}
	}
	f, fty = e.implicitArgs(hx, f, fty, expected)
	if len(holes) > 0 {
		if expected != nil {
			e.unify(hx.Pos(), fty, expected) // a failure is reported by the caller
		}
		e.synthInstances(false)
		e.proveHoles(holes)
	}
	e.synthInstances(false)
	return e.instantiate(f), e.instantiate(fty)
}

// propagate unifies the result type of f, after its n explicit arguments,
// with the type expected, before the arguments are elaborated, so that it
// can guide them. It does so only when the result does not depend on the
// arguments. A failure is not an error here: the caller checks.
func (e *elab) propagate(pos syntax.Pos, fty *kernel.Expr, n int, expected *kernel.Expr) {
	if expected == nil {
		return
	}
	t := fty
	for range n {
		t = e.whnf(pos, t)
		if t.Kind() != kernel.KPi || t.Info() != kernel.BDefault {
			return
		}
		t = t.Body()
	}
	if t.HasLooseBVars() {
		return
	}
	if r := e.whnf(pos, t); r.Kind() == kernel.KPi && r.Info() != kernel.BDefault {
		return // trailing implicit arguments: the caller decides
	}
	e.unify(pos, t, expected)
}

// implicitArgs supplies the leading implicit arguments of f as
// metavariables. If the expected type is itself an implicit function
// type, nothing is inserted.
func (e *elab) implicitArgs(hx syntax.Expr, f, fty *kernel.Expr, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	if expected != nil {
		if ex := e.whnf(hx.Pos(), expected); ex.Kind() == kernel.KPi && ex.Info() != kernel.BDefault {
			return f, fty
		}
	}
	for {
		pi := e.whnf(hx.Pos(), fty)
		if pi.Kind() != kernel.KPi || pi.Info() == kernel.BDefault {
			return f, fty
		}
		m := e.implicitMeta(pi, hx.Pos(), f)
		f, fty = apply(f, m), kernel.Instantiate(pi.Body(), m)
	}
}

// implicitArg elaborates a bracket argument for the parameter pi: a hole
// is a metavariable named after the parameter.
func (e *elab) implicitArg(a syntax.Expr, pi, f *kernel.Expr) *kernel.Expr {
	if _, ok := a.(*syntax.Hole); ok {
		return e.implicitMeta(pi, a.Pos(), f)
	}
	return e.check(a, pi.Type())
}

// bracketArgs applies f to a bracket list: positional arguments go to the
// leading implicit parameters in order, keyed ones by name, and the others
// become metavariables.
func (e *elab) bracketArgs(hx syntax.Expr, g argGroup, f, fty *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	keyed := g.bracket[0].Key != nil
	for _, a := range g.bracket[1:] {
		if (a.Key != nil) != keyed {
			e.fail(a.Value.Pos(), "cannot mix positional and keyed bracket arguments")
		}
	}
	if !keyed {
		if pi := e.whnf(g.pos, fty); len(g.bracket) == 1 && (pi.Kind() != kernel.KPi || pi.Info() == kernel.BDefault) {
			// No implicit parameters: index notation.
			return e.index(g.pos, f, fty, g.bracket[0].Value)
		}
		for _, a := range g.bracket {
			pi := e.whnf(a.Value.Pos(), fty)
			if pi.Kind() != kernel.KPi || pi.Info() == kernel.BDefault {
				e.fail(a.Value.Pos(), "too many bracket arguments")
			}
			arg := e.implicitArg(a.Value, pi, f)
			f, fty = apply(f, arg), kernel.Instantiate(pi.Body(), arg)
		}
		return f, fty
	}
	// Every key must name one of the leading implicit parameters.
	var names []string
	for t := e.whnf(g.pos, fty); t.Kind() == kernel.KPi && t.Info() != kernel.BDefault; {
		names = append(names, t.Name())
		t = e.whnf(g.pos, kernel.Instantiate(t.Body(), kernel.NewLocal(t.Name(), t.Info(), t.Type())))
	}
	for _, a := range g.bracket {
		if !slices.Contains(names, a.Key.Name) {
			e.fail(a.Key.Pos(), "no implicit parameter %s", a.Key.Name)
		}
	}
	used := make([]bool, len(g.bracket))
	for !allUsed(used) {
		pi := e.whnf(g.pos, fty)
		idx := -1
		for i, a := range g.bracket {
			if a.Key.Name == pi.Name() {
				idx = i
			}
		}
		var arg *kernel.Expr
		if idx < 0 {
			arg = e.implicitMeta(pi, hx.Pos(), f)
		} else {
			if used[idx] {
				e.fail(g.bracket[idx].Key.Pos(), "duplicate argument %s", pi.Name())
			}
			used[idx] = true
			arg = e.implicitArg(g.bracket[idx].Value, pi, f)
		}
		f, fty = apply(f, arg), kernel.Instantiate(pi.Body(), arg)
	}
	return f, fty
}

func allUsed(used []bool) bool {
	for _, u := range used {
		if !u {
			return false
		}
	}
	return true
}

// levelArgs takes the keyed level arguments out of a bracket list, and
// returns the rest, or nil if none is left.
func (e *elab) levelArgs(h *head, args []*syntax.TypeArg, levels []*kernel.Level) []*syntax.TypeArg {
	var rest []*syntax.TypeArg
	for _, a := range args {
		i := -1
		if a.Key != nil {
			for j, p := range h.lparams {
				if p == a.Key.Name {
					i = j
				}
			}
		}
		if i < 0 {
			rest = append(rest, a)
			continue
		}
		if levels[i] != nil {
			e.fail(a.Key.Pos(), "level %s given twice", a.Key.Name)
		}
		levels[i] = e.levelExpr(a.Value)
	}
	return rest
}

// conversion elaborates T(e) when T is a type (§5.6). It reports whether
// f is a type.
func (e *elab) conversion(hx syntax.Expr, f, fty *kernel.Expr, g argGroup) (*kernel.Expr, *kernel.Expr, bool) {
	s := e.whnf(hx.Pos(), fty)
	if s.Kind() != kernel.KSort || len(g.paren) == 0 {
		return nil, nil, false
	}
	if len(g.paren) != 1 {
		e.fail(g.pos, "a conversion takes one argument")
	}
	a := g.paren[0]
	t, ty := e.elab(a, f)
	mk := e.mark()
	if !e.unify(a.Pos(), ty, f) {
		e.undo(mk)
		if c := e.coerce(a.Pos(), t, ty, f); c != nil {
			return c, e.instantiate(f), true
		}
		f = e.instantiate(f)
		d := e.c.errorf(a.Pos(), "cannot convert %s to %s", e.str(t), e.str(f))
		d.Notef(a.Pos(), "found %s", e.str(ty))
		e.failDiag(d)
	}
	return e.instantiate(t), e.instantiate(f), true
}

// coerce returns t, of type ty, coerced to T through an instance of Coe,
// or nil.
func (e *elab) coerce(pos syntax.Pos, t, ty, T *kernel.Expr) *kernel.Expr {
	ty, T = e.instantiate(ty), e.instantiate(T)
	if e.hasMeta(ty) || e.hasMeta(T) {
		return nil
	}
	mk := e.mark()
	ls, inst, _ := e.resolveNow(pos, "Coe", ty, T)
	if inst == nil {
		e.undo(mk)
		return nil
	}
	return e.instantiate(kernel.App(preludeConst("Coe.coe", ls...), ty, T, inst, t))
}

// resolveNow resolves an instance of the prelude's class name applied to
// args, at once: metavariables among args are outputs. It returns the
// class's levels, the instance or nil, and the goal.
func (e *elab) resolveNow(pos syntax.Pos, name string, args ...*kernel.Expr) ([]*kernel.Level, *kernel.Expr, *kernel.Expr) {
	d, ok := e.c.env.Lookup(kernel.MkName(preludePath, name))
	if !ok {
		return nil, nil, nil
	}
	var ls []*kernel.Level
	for _, p := range d.LevelParams() {
		ls = append(ls, e.newLevelMeta(pos, p, "a level of "+name))
	}
	goal := kernel.Const(d.Name(), ls...)
	ty := kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), ls)
	for _, x := range args {
		pi := e.whnf(pos, ty)
		if pi.Kind() != kernel.KPi || !e.unify(pos, pi.Type(), e.inferType(pos, x)) {
			return ls, nil, goal
		}
		goal, ty = kernel.App(goal, x), kernel.Instantiate(pi.Body(), x)
	}
	r := &resolver{e: e, scope: e.scope, pos: pos}
	inst := r.resolve(e.instantiate(goal), 0)
	if r.ambiguous != "" {
		e.fail(pos, "%s", r.ambiguous)
	}
	return ls, inst, e.instantiate(goal)
}

// index elaborates c[i], index notation, through an instance of
// Index[C, I, E], which determines E (§5.6).
func (e *elab) index(pos syntax.Pos, c, C *kernel.Expr, x syntax.Expr) (*kernel.Expr, *kernel.Expr) {
	e.requirePrelude(pos, "Index")
	i, I := e.elab(x, nil)
	i, I, C = e.instantiate(i), e.instantiate(I), e.instantiate(C)
	E := e.freshType(pos, "the element type of "+e.str(C))
	ls, inst, goal := e.resolveNow(pos, "Index", C, I, E)
	if inst == nil {
		e.fail(pos, "cannot index %s: no instance of %s", e.str(c), e.str(goal))
	}
	E = e.instantiate(E)
	return e.instantiate(kernel.App(preludeConst("Index.index", ls...), C, I, E, inst, c, i)), E
}

// head elaborates the head of an application: a local, a constant, a
// member of a type's namespace, or any other term.
func (e *elab) head(x syntax.Expr, expected *kernel.Expr, bracketFirst bool) *head {
	switch x := x.(type) {
	case *syntax.Name:
		if v := e.local(x.Name); v != nil {
			e.noteUse(v, x.Pos())
			var obj *Object
			if b := e.binding(v); b != nil && b.v != nil {
				obj = b.v.obj
			}
			e.recordTerm(syntax.Span{From: x.Pos(), To: x.End()}, obj, x.Name, v.Type())
			return &head{term: v, ty: v.Type()}
		}
		obj := e.c.lookup(x.Name)
		if obj == nil && !bracketFirst {
			obj = e.ctorOf(expected, x.Name)
		}
		if obj == nil {
			e.failUndefined(x.Pos(), x.Name, e.nameCandidates(), "", "undefined: %s", x.Name)
		}
		return e.constant(x, obj)
	case *syntax.Select:
		if n, ok := e.isImportName(x.X); ok {
			obj, _ := e.c.qualified(n, x.Sel)
			e.recordPackage(n)
			return e.constant(x, obj)
		}
		if m := e.qualifiedMethod(x); m != nil {
			e.recordNamespace(x.X)
			return e.constant(x, m)
		}
		if obj := e.namespace(x.X); obj != nil {
			e.recordNamespace(x.X)
			m := e.c.method(obj, x.Sel.Name)
			if m == nil {
				e.failUndefined(x.Sel.Pos(), x.Sel.Name, e.memberCandidates(obj), obj.Name+".", "undefined: %s.%s", obj.Name, x.Sel.Name)
			}
			if !e.c.visible(m) {
				e.fail(x.Sel.Pos(), "cannot refer to unexported name %s.%s", obj.Name, x.Sel.Name)
			}
			e.unambiguous(x.Sel.Pos(), obj, x.Sel.Name)
			return e.constant(x, m)
		}
		if m := e.equation(x); m != nil {
			return e.constant(x, m)
		}
		return e.selector(x)
	}
	t, ty := e.elab(x, nil)
	return &head{term: t, ty: ty}
}

// ctorOf returns the constructor name of the type expected, whose head is
// an inductive type, or nil.
func (e *elab) ctorOf(expected *kernel.Expr, name string) *Object {
	if expected == nil {
		return nil
	}
	f, _ := kernel.AppArgs(e.whnf(syntax.NoPos, expected))
	if f.Kind() != kernel.KConst {
		return nil
	}
	if t := e.c.object(f.ConstName()); t != nil {
		if m := t.Members[name]; m != nil && m.Kind == ObjCtor && e.c.visible(m) {
			return m
		}
	}
	return nil
}

// namespace returns the type that x names, if x is a name of a type that
// no local shadows. An alias names the type it stands for.
func (e *elab) namespace(x syntax.Expr) *Object {
	if s, ok := x.(*syntax.Select); ok {
		if n, ok := e.isImportName(s.X); ok {
			// pkg.T, a type of an imported package.
			pkg := e.c.importNamed(n.Name)
			if obj := pkg.Scope[s.Sel.Name]; obj != nil && isExported(s.Sel.Name) && (isInductive(obj) || obj.Members != nil || obj.Kind == ObjAxiom && e.c.sortAxiom(obj)) {
				return obj
			}
			return nil
		}
		// An auxiliary type of a nested inductive type, as Tree.List.
		if t := e.namespace(s.X); t != nil {
			if m := t.Members[s.Sel.Name]; m != nil && isInductive(m) {
				return m
			}
		}
		return nil
	}
	n, ok := x.(*syntax.Name)
	if !ok || e.local(n.Name) != nil {
		return nil
	}
	if t := e.c.typeObject(n.Name); t != nil {
		return t
	}
	if obj := e.c.lookup(n.Name); obj != nil && obj.Members != nil {
		return obj // as Quot
	}
	return nil
}

// selector elaborates x.f on a value: a field projection, or a method
// applied to x (§5.1).
func (e *elab) selector(x *syntax.Select) *head {
	v, ty := e.elab(x.X, nil)
	v, ty = e.instantiate(v), e.instantiate(ty)
	if t, pty, ok := e.projection(x, v, ty); ok {
		e.recordTerm(syntax.Span{From: x.Sel.Pos(), To: x.Sel.End()}, e.fieldObject(t, x.Sel.Name), "", pty)
		return &head{term: t, ty: pty}
	}
	f, _ := kernel.AppArgs(e.whnf(x.Pos(), ty))
	if f.Kind() == kernel.KConst {
		if t := e.c.object(f.ConstName()); t != nil {
			if m := e.c.method(t, x.Sel.Name); m != nil && (m.Kind == ObjFunc || m.Kind == ObjTheorem || m.Kind == ObjAxiom) && e.c.visible(m) {
				e.unambiguous(x.Sel.Pos(), t, x.Sel.Name)
				h := e.constant(x, m)
				h.recv, h.recvTy = v, ty
				return h
			}
		}
	}
	var cands []string
	if f.Kind() == kernel.KConst {
		if t := e.c.object(f.ConstName()); t != nil {
			cands = e.memberCandidates(t)
		}
	}
	e.failUndefined(x.Sel.Pos(), x.Sel.Name, cands, "", "%s has no field or method %s", e.str(ty), x.Sel.Name)
	return nil
}

// constant returns the head for a package or prelude object.
func (e *elab) constant(x syntax.Expr, obj *Object) *head {
	if obj.Kind == ObjField {
		e.fail(x.Pos(), "%s is a field: select it from a value", obj.Name)
	}
	span := syntax.Span{From: x.Pos(), To: x.End()}
	if s, ok := x.(*syntax.Select); ok {
		span = syntax.Span{From: s.Sel.Pos(), To: s.Sel.End()}
	}
	if v := e.c.groupLocals[obj]; v != nil {
		e.recordTerm(span, obj, "", v.Type())
		if e.c.recOccs != nil && (obj.Kind == ObjFunc || obj.Kind == ObjTheorem) {
			// Each use of a member of a recursive group is a local of
			// its own, which locates it for the termination check.
			u := kernel.NewLocal(v.Name(), kernel.BDefault, v.Type())
			e.c.recOccs[u.ID()] = recOcc{obj: obj, pos: x.Pos()}
			v = u
		}
		return &head{term: v, ty: v.Type()}
	}
	d, ok := e.c.env.Lookup(obj.KName)
	if !ok {
		e.fail(x.Pos(), "%s is not declared yet", obj.Name)
	}
	e.recordTerm(span, obj, "", d.Type())
	if obj.Kind == ObjAlias {
		// Aliases are unfolded where they are used (§6.7.1).
		return &head{term: d.Value(), ty: d.Type(), obj: obj, lparams: d.LevelParams()}
	}
	return &head{term: kernel.Const(obj.KName), ty: d.Type(), obj: obj, lparams: d.LevelParams()}
}

// waitsForType reports whether the head x is an unqualified constructor
// whose type is not known yet: the expected type is a metavariable.
func (e *elab) waitsForType(x syntax.Expr, bracketFirst bool, expected *kernel.Expr) bool {
	n, ok := x.(*syntax.Name)
	if !ok || bracketFirst || e.final || e.local(n.Name) != nil || e.c.lookup(n.Name) != nil {
		return false
	}
	return e.isMetaHead(x.Pos(), expected)
}

// noteUse records the first use of a variable.
func (e *elab) noteUse(x *kernel.Expr, pos syntax.Pos) {
	if !slices.Contains(e.varLocals, x) {
		return
	}
	if e.varUse == nil {
		e.varUse = map[uint64]syntax.Pos{}
	}
	if _, ok := e.varUse[x.ID()]; !ok {
		e.varUse[x.ID()] = pos
	}
}
