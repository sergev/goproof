package elab

import (
	"slices"
	"strconv"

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
	lvars    []string // their level variables, or nil if given
}

// levelVars tracks the level variables of one application, and their
// solutions (§5.2).
type levelVars struct {
	names []string
	vals  []*kernel.Level // nil while unsolved
}

func (lv *levelVars) has(name string) int {
	for i, n := range lv.names {
		if n == name {
			return i
		}
	}
	return -1
}

// subst replaces the solved level variables of t.
func (lv *levelVars) subst(t *kernel.Expr) *kernel.Expr {
	var ps []string
	var ls []*kernel.Level
	for i, v := range lv.vals {
		if v != nil {
			ps = append(ps, lv.names[i])
			ls = append(ls, v)
		}
	}
	return kernel.InstantiateLevelParams(t, ps, ls)
}

func (lv *levelVars) unsolved() int {
	for i, v := range lv.vals {
		if v == nil {
			return i
		}
	}
	return -1
}

// mentions reports whether t mentions an unsolved level variable.
func (lv *levelVars) mentions(t *kernel.Expr) bool {
	if lv.unsolved() < 0 || !t.HasLevelParam() {
		return false
	}
	found := false
	var level func(l *kernel.Level)
	level = func(l *kernel.Level) {
		switch l.Kind() {
		case kernel.LevelParam:
			if i := lv.has(l.ParamName()); i >= 0 && lv.vals[i] == nil {
				found = true
			}
		case kernel.LevelSucc, kernel.LevelMax, kernel.LevelIMax:
			a, b := l.Args()
			level(a)
			if b != nil {
				level(b)
			}
		}
	}
	var walk func(t *kernel.Expr)
	walk = func(t *kernel.Expr) {
		if found || !t.HasLevelParam() {
			return
		}
		switch t.Kind() {
		case kernel.KSort:
			level(t.SortLevel())
		case kernel.KConst:
			for _, l := range t.Levels() {
				level(l)
			}
		case kernel.KApp:
			walk(t.Fn())
			walk(t.Arg())
		case kernel.KLam, kernel.KPi:
			walk(t.Type())
			walk(t.Body())
		case kernel.KLet:
			walk(t.Type())
			walk(t.Value())
			walk(t.Body())
		case kernel.KProj:
			walk(t.Arg())
		}
	}
	walk(t)
	return found
}

// match solves level variables so that pattern, which mentions them,
// matches t, where the two have the same shape. It solves what it can,
// and leaves the rest.
func (lv *levelVars) match(p, t *kernel.Expr) {
	if p.Kind() != t.Kind() || !lv.mentions(p) {
		return
	}
	switch p.Kind() {
	case kernel.KSort:
		lv.matchLevel(p.SortLevel(), t.SortLevel())
	case kernel.KConst:
		pl, tl := p.Levels(), t.Levels()
		if p.ConstName() == t.ConstName() && len(pl) == len(tl) {
			for i := range pl {
				lv.matchLevel(pl[i], tl[i])
			}
		}
	case kernel.KApp:
		lv.match(p.Fn(), t.Fn())
		lv.match(p.Arg(), t.Arg())
	case kernel.KLam, kernel.KPi:
		lv.match(p.Type(), t.Type())
		lv.match(p.Body(), t.Body())
	}
}

// matchLevel solves a level variable v from v + k = l.
func (lv *levelVars) matchLevel(p, l *kernel.Level) {
	base, k := p.Offset()
	if base.Kind() != kernel.LevelParam {
		return
	}
	i := lv.has(base.ParamName())
	if i < 0 || lv.vals[i] != nil {
		return
	}
	lb, n := l.Offset()
	if n < k {
		return
	}
	lv.vals[i] = succN(lb, n-k)
}

// app elaborates a name, a selector, or an application (§5.6).
func (e *elab) app(x syntax.Expr, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	hx, groups := spine(x)
	bracketFirst := len(groups) > 0 && !groups[0].isParen
	h := e.head(hx, expected, bracketFirst)
	lv := &levelVars{}
	var givenLevels []*kernel.Level
	// A constructor without bracket arguments takes the parameters and
	// levels of its type from the expected type (§5.1).
	var params []*kernel.Expr
	if h.obj != nil && h.obj.Kind == ObjCtor && !bracketFirst && expected != nil {
		params, givenLevels = e.paramsFromExpected(h.obj, expected)
	}
	if len(h.lparams) > 0 {
		// Keyed level arguments come in the first bracket list.
		if givenLevels == nil {
			givenLevels = make([]*kernel.Level, len(h.lparams))
		}
		if bracketFirst {
			groups[0].bracket = e.levelArgs(h, groups[0].bracket, givenLevels)
			if groups[0].bracket == nil {
				groups = groups[1:]
			}
		}
		levels := make([]*kernel.Level, len(h.lparams))
		for i, p := range h.lparams {
			if givenLevels[i] != nil {
				levels[i] = givenLevels[i]
				continue
			}
			e.nlvars++
			name := "?" + p + strconv.Itoa(e.nlvars)
			lv.names = append(lv.names, name)
			lv.vals = append(lv.vals, nil)
			levels[i] = kernel.LParam(name)
		}
		if h.obj.Kind == ObjAlias {
			h.term = kernel.InstantiateLevelParams(h.term, h.lparams, levels)
		} else {
			h.term = kernel.Const(h.obj.KName, levels...)
		}
		h.ty = kernel.InstantiateLevelParams(h.ty, h.lparams, levels)
	}
	f, fty := h.term, h.ty
	for _, p := range params {
		pi := e.whnf(hx.Pos(), fty)
		f, fty = kernel.App(f, p), kernel.Instantiate(pi.Body(), p)
	}
	if len(groups) > 0 && groups[0].isParen {
		if r, rty, ok := e.conversion(hx, f, fty, groups[0], lv); ok {
			if len(groups) > 1 {
				e.fail(groups[1].pos, "a conversion takes one argument")
			}
			return r, rty
		}
	}
	for _, g := range groups {
		if g.isParen {
			for _, a := range g.paren {
				f, fty = e.implicitArgs(hx, f, fty, lv, nil)
				pi := e.whnf(a.Pos(), fty)
				if pi.Kind() != kernel.KPi {
					e.fail(a.Pos(), "too many arguments: %s is not a function", e.str(lv.subst(f)))
				}
				arg := e.argument(a, pi.Type(), lv)
				f, fty = apply(f, arg), kernel.Instantiate(pi.Body(), arg)
			}
			continue
		}
		f, fty = e.bracketArgs(hx, g, f, fty, lv)
	}
	f, fty = e.implicitArgs(hx, f, fty, lv, expected)
	if lv.unsolved() >= 0 && expected != nil {
		lv.match(fty, expected)
	}
	if i := lv.unsolved(); i >= 0 {
		p := h.lparams[0]
		for j, q := range h.lparams {
			if givenLevels[j] == nil {
				if i == 0 {
					p = q
					break
				}
				i--
			}
		}
		e.fail(hx.Pos(), "cannot determine universe level %s of %s: give it as %s[%s: …]", p, h.obj.Name, h.obj.Name, p)
	}
	return lv.subst(f), lv.subst(fty)
}

// argument elaborates an argument against the binder type dom. If dom
// mentions unsolved level variables, the argument is elaborated on its
// own, and its type solves them.
func (e *elab) argument(a syntax.Expr, dom *kernel.Expr, lv *levelVars) *kernel.Expr {
	dom = lv.subst(dom)
	if !lv.mentions(dom) {
		return e.check(a, dom)
	}
	arg, ty := e.elab(a, nil)
	lv.match(dom, ty)
	if lv.mentions(dom) {
		lv.match(dom, e.whnf(a.Pos(), ty))
	}
	if lv.mentions(dom) {
		return arg // reported at the end of the application
	}
	e.ensure(a, ty, lv.subst(dom))
	return arg
}

// implicitArgs supplies the leading implicit arguments of f. M4 infers
// none: an implicit parameter needs a bracket argument. If the expected
// type is itself an implicit function type, nothing is inserted.
func (e *elab) implicitArgs(hx syntax.Expr, f, fty *kernel.Expr, lv *levelVars, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	pi := e.whnf(hx.Pos(), lv.subst(fty))
	if pi.Kind() != kernel.KPi || pi.Info() == kernel.BDefault {
		return f, fty
	}
	if expected != nil {
		if ex := e.whnf(hx.Pos(), expected); ex.Kind() == kernel.KPi && ex.Info() != kernel.BDefault {
			return f, fty
		}
	}
	e.fail(hx.Pos(), "cannot infer %s: implicit arguments are inferred from M5; give it in brackets", pi.Name())
	return nil, nil
}

// bracketArgs applies f to a bracket list: positional arguments go to the
// leading implicit parameters in order, keyed ones by name.
func (e *elab) bracketArgs(hx syntax.Expr, g argGroup, f, fty *kernel.Expr, lv *levelVars) (*kernel.Expr, *kernel.Expr) {
	keyed := g.bracket[0].Key != nil
	for _, a := range g.bracket[1:] {
		if (a.Key != nil) != keyed {
			e.fail(a.Value.Pos(), "cannot mix positional and keyed bracket arguments")
		}
	}
	if !keyed {
		for _, a := range g.bracket {
			pi := e.whnf(a.Value.Pos(), lv.subst(fty))
			if pi.Kind() != kernel.KPi || pi.Info() == kernel.BDefault {
				e.fail(a.Value.Pos(), "too many bracket arguments")
			}
			arg := e.argument(a.Value, pi.Type(), lv)
			f, fty = apply(f, arg), kernel.Instantiate(pi.Body(), arg)
		}
		return f, fty
	}
	// Every key must name one of the leading implicit parameters.
	var names []string
	for t := e.whnf(g.pos, lv.subst(fty)); t.Kind() == kernel.KPi && t.Info() != kernel.BDefault; {
		names = append(names, t.Name())
		t = e.whnf(g.pos, kernel.Instantiate(t.Body(), kernel.NewLocal(t.Name(), t.Info(), t.Type())))
	}
	for _, a := range g.bracket {
		if !slices.Contains(names, a.Key.Name) {
			e.fail(a.Key.Pos(), "no implicit parameter %s", a.Key.Name)
		}
	}
	used := make([]bool, len(g.bracket))
	for {
		pi := e.whnf(g.pos, lv.subst(fty))
		if pi.Kind() != kernel.KPi || pi.Info() == kernel.BDefault {
			break
		}
		idx := -1
		for i, a := range g.bracket {
			if a.Key.Name == pi.Name() {
				idx = i
			}
		}
		if idx < 0 {
			if allUsed(used) {
				break // the rest are inferred, or reported
			}
			e.fail(hx.Pos(), "cannot infer %s: implicit arguments are inferred from M5; give it in brackets", pi.Name())
		}
		used[idx] = true
		arg := e.argument(g.bracket[idx].Value, pi.Type(), lv)
		f, fty = apply(f, arg), kernel.Instantiate(pi.Body(), arg)
	}
	for i, a := range g.bracket {
		if !used[i] {
			e.fail(a.Key.Pos(), "no implicit parameter %s", a.Key.Name)
		}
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
func (e *elab) conversion(hx syntax.Expr, f, fty *kernel.Expr, g argGroup, lv *levelVars) (*kernel.Expr, *kernel.Expr, bool) {
	s := e.whnf(hx.Pos(), lv.subst(fty))
	if s.Kind() != kernel.KSort || len(g.paren) == 0 {
		return nil, nil, false
	}
	if len(g.paren) != 1 {
		e.fail(g.pos, "a conversion takes one argument")
	}
	a := g.paren[0]
	t, ty := e.elab(a, lv.subst(f))
	lv.match(f, ty)
	if lv.unsolved() >= 0 {
		e.fail(hx.Pos(), "cannot determine the universe levels of %s", e.str(lv.subst(f)))
	}
	f = lv.subst(f)
	if !e.isDefEq(a.Pos(), ty, f) {
		d := e.c.errorf(a.Pos(), "cannot convert %s to %s", e.str(t), e.str(f))
		d.Notef(a.Pos(), "found %s", e.str(ty))
		e.failDiag(d)
	}
	return t, f, true
}

// head elaborates the head of an application: a local, a constant, a
// member of a type's namespace, or any other term.
func (e *elab) head(x syntax.Expr, expected *kernel.Expr, bracketFirst bool) *head {
	switch x := x.(type) {
	case *syntax.Name:
		if v := e.local(x.Name); v != nil {
			return &head{term: v, ty: v.Type()}
		}
		obj := e.c.lookup(x.Name)
		if obj == nil && expected != nil && !bracketFirst {
			obj = e.ctorOf(expected, x.Name)
		}
		if obj == nil {
			e.fail(x.Pos(), "undefined: %s", x.Name)
		}
		return e.constant(x, obj)
	case *syntax.Select:
		if obj := e.namespace(x.X); obj != nil {
			m := obj.Members[x.Sel.Name]
			if m == nil {
				e.fail(x.Sel.Pos(), "undefined: %s.%s", obj.Name, x.Sel.Name)
			}
			return e.constant(x, m)
		}
		t, ty := e.projection(x)
		return &head{term: t, ty: ty}
	}
	t, ty := e.elab(x, nil)
	return &head{term: t, ty: ty}
}

// ctorOf returns the constructor name of the type expected, whose head is
// an inductive type, or nil.
func (e *elab) ctorOf(expected *kernel.Expr, name string) *Object {
	f, _ := kernel.AppArgs(e.whnf(syntax.NoPos, expected))
	if f.Kind() != kernel.KConst {
		return nil
	}
	if t := e.c.object(f.ConstName()); t != nil {
		if m := t.Members[name]; m != nil && m.Kind == ObjCtor {
			return m
		}
	}
	return nil
}

// paramsFromExpected returns the parameters and levels of a constructor's
// type, read off the expected type, or nil if it is not that type.
func (e *elab) paramsFromExpected(ctor *Object, expected *kernel.Expr) ([]*kernel.Expr, []*kernel.Level) {
	f, args := kernel.AppArgs(e.whnf(syntax.NoPos, expected))
	if f.Kind() != kernel.KConst || ctor.Parent == nil || f.ConstName() != ctor.Parent.KName {
		return nil, nil
	}
	d, ok := e.c.env.Lookup(ctor.KName)
	if !ok {
		return nil, nil
	}
	ci, _ := d.Ctor()
	if len(args) < ci.NumParams {
		return nil, nil
	}
	return args[:ci.NumParams], f.Levels()
}

// namespace returns the type that x names, if x is a name of a type that
// no local shadows.
func (e *elab) namespace(x syntax.Expr) *Object {
	n, ok := x.(*syntax.Name)
	if !ok || e.local(n.Name) != nil {
		return nil
	}
	if obj := e.c.lookup(n.Name); obj != nil && obj.Members != nil {
		return obj
	}
	return nil
}

// constant returns the head for a package or prelude object.
func (e *elab) constant(x syntax.Expr, obj *Object) *head {
	if obj.Kind == ObjField {
		e.fail(x.Pos(), "%s is a field: select it from a value", obj.Name)
	}
	if v := e.c.groupLocals[obj]; v != nil {
		return &head{term: v, ty: v.Type()}
	}
	d, ok := e.c.env.Lookup(obj.KName)
	if !ok {
		e.fail(x.Pos(), "%s is not declared yet", obj.Name)
	}
	if obj.Kind == ObjAlias {
		// Aliases are unfolded where they are used (§6.7.1).
		return &head{term: d.Value(), ty: d.Type(), obj: obj, lparams: d.LevelParams()}
	}
	return &head{term: kernel.Const(obj.KName), ty: d.Type(), obj: obj, lparams: d.LevelParams()}
}
