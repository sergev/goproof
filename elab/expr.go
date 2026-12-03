package elab

import (
	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

// elab elaborates the terms of one declaration.
type elab struct {
	c       *checker
	tc      *kernel.TypeChecker
	lparams []string // the declaration's level parameters
	scope   []binding
	mctx    metaCtx
	pending []pending // postponed elaboration
	eqStep  bool      // matching an equation's left side (equationStep)
	// resuming is set while pending elaboration resumes, and final at the
	// end of the declaration, when nothing waits any more.
	resuming, final bool
	failed          bool // an error has been reported: the declaration fails

	instProblems []instProblem     // pending instance problems (resolve.go)
	instCache    [][2]*kernel.Expr // goals solved, and their instances
	retries      int               // applications elaborated again (app)

	vars      []*variable           // the variables in scope (§6.4)
	fileVars  []*variable           // all variables of the file so far
	varLocals []*kernel.Expr        // the term variables, as locals
	varUse    map[uint64]syntax.Pos // the first use of each variable

	simpUsed *simpUsage // the rules of a simp? running
}

// binding is a local name in scope.
type binding struct {
	name string
	fvar *kernel.Expr
	v    *variable // for a variable
}

// bailout aborts the elaboration of a declaration after an error.
type bailout struct{}

func (c *checker) newElab(lparams []string) *elab {
	return &elab{c: c, tc: c.env.NewTypeChecker(lparams), lparams: lparams}
}

// protect runs f, and reports whether it finished without an error.
func (e *elab) protect(f func()) (ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if _, isBailout := r.(bailout); !isBailout {
				panic(r)
			}
			ok = false
		}
	}()
	f()
	return true
}

// fail reports an error and abandons the declaration.
func (e *elab) fail(pos syntax.Pos, format string, args ...any) {
	e.c.errorf(pos, format, args...)
	panic(bailout{})
}

// failDiag abandons the declaration after a reported error.
func (e *elab) failDiag(*diag.Diagnostic) { panic(bailout{}) }

func (e *elab) str(t *kernel.Expr) string { return e.c.printer.String(t) }

// kernelError reports a failure of the kernel's type checker. It means
// the elaborator built an ill-typed term: a bug.
func (e *elab) kernelError(pos syntax.Pos, err error) {
	e.c.stopIfInterrupted(err)
	e.fail(pos, "internal error: %v", err)
}

func (e *elab) inferType(pos syntax.Pos, t *kernel.Expr) *kernel.Expr {
	ts, olds, news := e.refresh(t)
	ty, err := e.tc.InferOnly(ts[0])
	if err != nil {
		e.kernelError(pos, err)
	}
	return unrefresh(ty, olds, news)
}

func (e *elab) whnf(pos syntax.Pos, t *kernel.Expr) *kernel.Expr {
	r, err := e.tc.WHNF(e.instantiate(t))
	if err != nil {
		e.kernelError(pos, err)
	}
	return r
}

func (e *elab) isDefEq(pos syntax.Pos, a, b *kernel.Expr) bool {
	ts, _, _ := e.refresh(a, b)
	ok, err := e.tc.IsDefEq(ts[0], ts[1])
	if err != nil {
		e.kernelError(pos, err)
	}
	return ok
}

// push brings a local into scope.
func (e *elab) push(name string, fvar *kernel.Expr) {
	e.scope = append(e.scope, binding{name: name, fvar: fvar})
}

// pop removes the last n locals from scope.
func (e *elab) pop(n int) { e.scope = e.scope[:len(e.scope)-n] }

func (e *elab) local(name string) *kernel.Expr {
	for i := len(e.scope) - 1; i >= 0; i-- {
		if e.scope[i].name == name {
			return e.scope[i].fvar
		}
	}
	return nil
}

// sortOf returns the universe level of type ty, the type of x.
func (e *elab) sortOf(x syntax.Node, ty *kernel.Expr) *kernel.Level {
	return e.sortLevel(x, ty, e.inferType(x.Pos(), ty))
}

// typ elaborates x as a type, and returns it with its universe level.
func (e *elab) typ(x syntax.Expr) (t *kernel.Expr, l *kernel.Level) {
	e.recovering(func() {
		var tt *kernel.Expr
		t, tt = e.elab(x, nil)
		l = e.sortLevel(x, t, tt)
	}, func() {
		l = e.newLevelMeta(x.Pos(), "u", "the universe of an error")
		t = e.errorTerm(kernel.Sort(l))
	})
	return t, l
}

// recovering runs f. If f fails with an error, which has been reported,
// the declaration has failed, but elaboration goes on with what instead
// supplies: an error term, so that independent errors are reported too.
func (e *elab) recovering(f, instead func()) {
	scope, resuming, final := len(e.scope), e.resuming, e.final
	failed := true
	func() {
		defer func() {
			if r := recover(); r != nil {
				if _, ok := r.(bailout); !ok {
					panic(r)
				}
			}
		}()
		f()
		failed = false
	}()
	if failed {
		e.scope, e.resuming, e.final = e.scope[:scope], resuming, final
		e.failed = true
		instead()
	}
}

// errorTerm stands for a term that failed to elaborate. It is a
// metavariable, so that it fits wherever it is used, and what it causes
// is not reported.
func (e *elab) errorTerm(ty *kernel.Expr) *kernel.Expr {
	return e.newMeta(ty, syntax.NoPos, "error", "error")
}

// sortLevel returns the level of the universe tt, the type of t. A
// metavariable becomes a universe.
func (e *elab) sortLevel(x syntax.Node, t, tt *kernel.Expr) *kernel.Level {
	s := e.whnf(x.Pos(), tt)
	if s.Kind() != kernel.KSort && e.isMetaHead(x.Pos(), s) {
		u := e.newLevelMeta(x.Pos(), "u", "the universe of "+e.str(t))
		if e.unify(x.Pos(), s, kernel.Sort(u)) {
			s = kernel.Sort(e.instLevel(u))
		}
	}
	if s.Kind() != kernel.KSort {
		e.fail(x.Pos(), "%s is not a type", e.str(t))
	}
	return s.SortLevel()
}

// freshType returns a metavariable for an unknown type.
func (e *elab) freshType(pos syntax.Pos, what string) *kernel.Expr {
	u := e.newLevelMeta(pos, "u", "the universe of "+what)
	return e.newMeta(kernel.Sort(u), pos, "T", what)
}

// check elaborates x against the type expected.
func (e *elab) check(x syntax.Expr, expected *kernel.Expr) (t *kernel.Expr) {
	e.recovering(func() {
		if lam, ok := e.implicitLambda(x, expected); ok {
			t = lam
			return
		}
		var ty *kernel.Expr
		t, ty = e.elab(x, expected)
		e.ensure(x, ty, expected)
		e.resume(false)
	}, func() {
		t = e.errorTerm(expected)
	})
	return e.instantiate(t)
}

// implicitLambda elaborates x against an expected type written with
// leading implicit parameters, as func[xs](…) { x } (§5.6): the parameters are
// locals, and x is checked against the rest, with its own implicit
// arguments inserted. A function literal gives its own parameters, and a
// proof introduces them.
func (e *elab) implicitLambda(x syntax.Expr, expected *kernel.Expr) (*kernel.Expr, bool) {
	if expected == nil {
		return nil, false
	}
	switch x.(type) {
	case *syntax.FuncLit, *syntax.Hole, *syntax.ProofExpr:
		return nil, false
	}
	// Only a type written as an implicit function type, not one that a
	// definition unfolds to: Transitive(r) stays as it is.
	ex := betaAll(e.instantiate(expected))
	if ex.Kind() != kernel.KPi || ex.Info() == kernel.BDefault {
		return nil, false
	}
	var xs []*kernel.Expr
	for ex.Kind() == kernel.KPi && ex.Info() != kernel.BDefault {
		l := kernel.NewLocal(ex.Name(), ex.Info(), ex.Type())
		xs = append(xs, l)
		e.push("_", l) // not a name the term can refer to
		ex = betaAll(kernel.Instantiate(ex.Body(), l))
	}
	t := e.check(x, ex)
	e.pop(len(xs))
	return e.lamOver(xs, t), true
}

// ensure checks that the type ty of x is the type expected.
func (e *elab) ensure(x syntax.Node, ty, expected *kernel.Expr) {
	if !e.unify(x.Pos(), ty, expected) {
		e.mismatch(x.Pos(), "type mismatch", e.instantiate(expected), e.instantiate(ty))
	}
}

func (e *elab) mismatch(pos syntax.Pos, msg string, expected, found *kernel.Expr) {
	d := e.c.errorf(pos, "%s", msg)
	exp, fnd := e.distinct(expected, found)
	d.Notef(pos, "expected %s", exp)
	d.Notef(pos, "found    %s", fnd)
	fuel := 16
	if x, y := e.firstDiff(expected, found, &fuel); x != expected || y != found {
		xs, ys := e.distinct(x, y)
		d.Notef(pos, "first difference: expected %s, found %s", xs, ys)
	}
	e.failDiag(d)
}

// firstDiff returns the first subterms of a and b that differ, for a
// mismatch (Appendix B): the arguments of the same function that are not
// definitionally equal, in order. Definitions at the heads are unfolded,
// up to fuel steps, until the heads are the same.
func (e *elab) firstDiff(a, b *kernel.Expr, fuel *int) (*kernel.Expr, *kernel.Expr) {
	same := func(x, y *kernel.Expr) bool {
		ts, _, _ := e.refresh(x, y)
		ok, err := e.tc.IsDefEq(ts[0], ts[1])
		return err == nil && ok
	}
	fa, as := kernel.AppArgs(a)
	fb, bs := kernel.AppArgs(b)
	if fa.Kind() == kernel.KConst && fb.Kind() == kernel.KConst && fa.ConstName() == fb.ConstName() && len(as) == len(bs) {
		for i := range as {
			if !same(as[i], bs[i]) {
				return e.firstDiff(as[i], bs[i], fuel)
			}
		}
		return a, b
	}
	if *fuel <= 0 {
		return a, b
	}
	*fuel--
	// Unfold the side whose head is the higher definition.
	unfold := func(t *kernel.Expr) *kernel.Expr {
		if w, err := e.tc.WHNFCore(t); err == nil && w != t {
			return w
		}
		if u, err := e.tc.Unfold(t); err == nil && u != nil {
			return u
		}
		return nil
	}
	if e.height(fa) >= e.height(fb) {
		if u := unfold(a); u != nil {
			return e.firstDiff(u, b, fuel)
		}
		if u := unfold(b); u != nil {
			return e.firstDiff(a, u, fuel)
		}
	} else {
		if u := unfold(b); u != nil {
			return e.firstDiff(a, u, fuel)
		}
		if u := unfold(a); u != nil {
			return e.firstDiff(u, b, fuel)
		}
	}
	return a, b
}

// height returns the definitional height of a constant, or 0.
func (e *elab) height(f *kernel.Expr) int {
	if f.Kind() != kernel.KConst {
		return 0
	}
	d, ok := e.c.env.Lookup(f.ConstName())
	if !ok {
		return 0
	}
	return d.Height()
}

// distinct prints a and b so that they differ, if they do: with implicit
// arguments, and then with universe levels.
func (e *elab) distinct(a, b *kernel.Expr) (string, string) {
	p := &e.c.printer
	defer func() { p.Explicit, p.EqType, p.Levels = false, false, false }()
	sa, sb := p.String(a), p.String(b)
	if sa == sb {
		p.Explicit, p.EqType = true, true
		sa, sb = p.String(a), p.String(b)
	}
	if sa == sb {
		p.Levels = true
		sa, sb = p.String(a), p.String(b)
	}
	return sa, sb
}

// elab elaborates x. The type expected, if not nil, guides elaboration,
// but the result's type need not match it: callers check. It returns the
// term and its type.
func (e *elab) elab(x syntax.Expr, expected *kernel.Expr) (term, typ *kernel.Expr) {
	if e.c.conf.Info != nil {
		defer func() { e.recordTerm(syntax.Span{From: x.Pos(), To: x.End()}, nil, "", typ) }()
	}
	switch x := x.(type) {
	case *syntax.Paren:
		return e.elab(x.X, expected)
	case *syntax.Prop:
		return kernel.Sort(kernel.LZero()), kernel.Sort(kernel.LNum(1))
	case *syntax.Type:
		l := kernel.LNum(1)
		if x.Level != nil {
			l = kernel.LSucc(e.level(x.Level))
		}
		return kernel.Sort(l), kernel.Sort(kernel.LSucc(l))
	case *syntax.Sort:
		l := e.level(x.Level)
		return kernel.Sort(l), kernel.Sort(kernel.LSucc(l))
	case *syntax.Name, *syntax.Select, *syntax.Bracket, *syntax.Call:
		return e.app(x, expected)
	case *syntax.FuncType:
		return e.pi(x.Sig, x.Result, false)
	case *syntax.Forall:
		return e.pi(x.Sig, x.Body, true)
	case *syntax.Binary:
		return e.binary(x, expected)
	case *syntax.Unary:
		return e.unary(x, expected)
	case *syntax.IntLit:
		return e.intLit(x, expected)
	case *syntax.CharLit:
		e.requirePrelude(x.Pos(), "Char")
		return kernel.App(preludeConst("Char.OfNat"), kernel.NatLitU(uint64(x.Value))), preludeConst("Char")
	case *syntax.StringLit:
		e.requirePrelude(x.Pos(), "String")
		return kernel.StrLit(x.Value), preludeConst("String")
	case *syntax.Exists:
		return e.exists(x)
	case *syntax.CompositeLit:
		return e.compositeLit(x, expected)
	case *syntax.FuncLit:
		return e.funcLit(x, expected)
	case *syntax.Sorry:
		return e.sorry(x, expected)
	case *syntax.Hole:
		if expected == nil {
			expected = e.freshType(x.Pos(), "the type of the hole")
		}
		return e.newMeta(expected, x.Pos(), "_", "the hole"), expected
	case *syntax.If:
		return e.ifExpr(x, expected)
	case *syntax.Switch:
		return e.switchExpr(x, expected)
	case *syntax.Ellipsis:
		e.fail(x.Pos(), "... stands for the remaining arguments of a function, not for a value")
	case *syntax.ProofExpr:
		if expected == nil || e.isMetaHead(x.Pos(), expected) {
			e.fail(x.Pos(), "cannot infer what the proof proves: its expected type is not known")
		}
		return e.proof(x.Block, expected), expected
	}
	panic("unknown expression")
}

// level elaborates a universe level.
func (e *elab) level(l syntax.Level) *kernel.Level {
	switch l := l.(type) {
	case *syntax.LevelNum:
		return kernel.LNum(l.Value)
	case *syntax.LevelParam:
		return e.levelParam(l.Pos(), l.Name)
	case *syntax.LevelAdd:
		return succN(e.level(l.Base), l.Offset)
	case *syntax.LevelMax:
		return kernel.LMax(e.level(l.X), e.level(l.Y))
	case *syntax.LevelIMax:
		return kernel.LIMax(e.level(l.X), e.level(l.Y))
	case *syntax.LevelParen:
		return e.level(l.X)
	}
	panic("unknown level")
}

func (e *elab) levelParam(pos syntax.Pos, name string) *kernel.Level {
	for _, p := range e.lparams {
		if p == name {
			return kernel.LParam(name)
		}
	}
	e.fail(pos, "undefined level: %s", name)
	return nil
}

// levelExpr elaborates an expression that denotes a level: the value of
// a keyed level argument, as in ULift[v: u + 1].
func (e *elab) levelExpr(x syntax.Expr) *kernel.Level {
	switch x := x.(type) {
	case *syntax.IntLit:
		if x.Value.IsInt64() && x.Value.Int64() < 1<<16 {
			return kernel.LNum(int(x.Value.Int64()))
		}
	case *syntax.Name:
		return e.levelParam(x.Pos(), x.Name)
	case *syntax.Paren:
		return e.levelExpr(x.X)
	case *syntax.Binary:
		if n, ok := x.Y.(*syntax.IntLit); ok && x.Op == syntax.Add && n.Value.IsInt64() && n.Value.Int64() < 1<<16 {
			return succN(e.levelExpr(x.X), int(n.Value.Int64()))
		}
	case *syntax.Call:
		if f, ok := x.Fun.(*syntax.Name); ok && len(x.Args) == 2 && (f.Name == "max" || f.Name == "imax") {
			a, b := e.levelExpr(x.Args[0]), e.levelExpr(x.Args[1])
			if f.Name == "max" {
				return kernel.LMax(a, b)
			}
			return kernel.LIMax(a, b)
		}
	}
	e.fail(x.Pos(), "not a universe level")
	return nil
}

// params elaborates parameters and brings them into scope. It returns the
// free variables. Bare names, in quantifiers and literals, take their
// types from typeOf, or from metavariables (§5.4, §5.5).
func (e *elab) params(ps []*syntax.ParamDecl, bi kernel.BinderInfo, typeOf func(i int) *kernel.Expr) []*kernel.Expr {
	var out []*kernel.Expr
	for _, p := range ps {
		if p.Level {
			e.fail(p.Names[0].Pos(), "level parameters may only be declared in declarations")
		}
		var ty *kernel.Expr
		if p.Type != nil {
			ty, _ = e.typ(p.Type)
		}
		names := p.Names
		if len(names) == 0 {
			names = []*syntax.Ident{{NamePos: p.Type.Pos(), Name: "_"}}
		}
		for k, id := range names {
			t := ty
			if k > 0 && bi == kernel.BImplicit && p.Type != nil {
				// [A, B Monoid]: each name gets its own Monoid[?M] to
				// settle (§5.3).
				t, _ = e.typ(p.Type)
			}
			if t == nil && typeOf != nil {
				t = typeOf(len(out))
			}
			if t == nil {
				t = e.freshType(id.Pos(), "the type of "+id.Name)
			}
			if bi == kernel.BImplicit {
				// Instance parameters (§5.3).
				xs := e.instanceParams(id.Name, t, p.Type)
				for _, x := range xs {
					out = append(out, x)
					e.push(x.Name(), x)
				}
				continue
			}
			x := kernel.NewLocal(id.Name, bi, t)
			out = append(out, x)
			e.push(id.Name, x)
		}
	}
	return out
}

// pi elaborates a function type or a forall.
func (e *elab) pi(sig *syntax.Signature, result syntax.Expr, forall bool) (*kernel.Expr, *kernel.Expr) {
	xs := e.params(sig.Implicit, kernel.BImplicit, nil)
	xs = append(xs, e.params(sig.Explicit, kernel.BDefault, nil)...)
	r, _ := e.typ(result)
	e.pop(len(xs))
	t := e.piOver(xs, r)
	return t, e.inferType(result.Pos(), t)
}

// funcLit elaborates a function literal. Parameters without types take
// them from the expected type.
func (e *elab) funcLit(x *syntax.FuncLit, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	if !e.final && untypedParams(x.Sig) && e.isMetaHead(x.Pos(), expected) {
		return e.postpone(x, expected)
	}
	var xs []*kernel.Expr
	exp := expected
	typeOf := func(bi kernel.BinderInfo) func(int) *kernel.Expr {
		return func(int) *kernel.Expr {
			if exp == nil {
				return nil
			}
			exp = e.whnf(x.Pos(), exp)
			if exp.Kind() != kernel.KPi || exp.Info() != bi {
				exp = nil
				return nil
			}
			return exp.Type()
		}
	}
	// next instantiates the expected type with the parameter just added.
	add := func(ps []*kernel.Expr) {
		for _, p := range ps {
			if exp != nil {
				exp = e.whnf(x.Pos(), exp)
				if exp.Kind() == kernel.KPi {
					exp = kernel.Instantiate(exp.Body(), p)
				} else {
					exp = nil
				}
			}
		}
		xs = append(xs, ps...)
	}
	for _, p := range x.Sig.Implicit {
		add(e.params([]*syntax.ParamDecl{p}, kernel.BImplicit, typeOf(kernel.BImplicit)))
	}
	for _, p := range x.Sig.Explicit {
		if p.Type != nil {
			add(e.params([]*syntax.ParamDecl{p}, kernel.BDefault, nil))
			continue
		}
		for _, id := range p.Names {
			add(e.params([]*syntax.ParamDecl{{Names: []*syntax.Ident{id}}}, kernel.BDefault, typeOf(kernel.BDefault)))
		}
	}
	var body, bodyTy *kernel.Expr
	if x.Result != nil {
		r, _ := e.typ(x.Result)
		body = e.block(x.Body, r)
		bodyTy = r
	} else {
		if exp == nil {
			exp = e.freshType(x.Body.Pos(), "the result type of the function literal")
		}
		body, bodyTy = e.block(x.Body, exp), exp
	}
	e.pop(len(xs))
	return e.lamOver(xs, body), e.piOver(xs, bodyTy)
}

// block elaborates a block against the type expected.
func (e *elab) block(b *syntax.Block, expected *kernel.Expr) *kernel.Expr {
	t, ty := e.blockInfer(b, expected)
	e.ensure(b.Value, ty, expected)
	return t
}

// blockInfer elaborates a block: its local definitions become lets
// (§5.10).
func (e *elab) blockInfer(b *syntax.Block, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	var lets []*kernel.Expr
	for i, d := range b.Decls {
		if d, ok := d.(*syntax.Define); ok && d.Rest.IsValid() {
			e.fail(d.Rest, "... in a destructuring is allowed in tactic blocks only")
		}
		if d, ok := d.(*syntax.Define); ok && len(d.Values) == 1 && len(d.Names) > 1 {
			t, ty := e.destructure(d, &syntax.Block{Span: syntax.Span{From: d.End(), To: b.End()}, Decls: b.Decls[i+1:], Value: b.Value}, expected)
			e.pop(len(lets))
			return e.lamOver(lets, t), e.piOver(lets, ty)
		}
		var names []*syntax.Ident
		var values []syntax.Expr
		var ty *kernel.Expr
		switch d := d.(type) {
		case *syntax.Define:
			names, values = d.Names, d.Values
		case *syntax.VarDef:
			names, values = d.Names, d.Values
			ty, _ = e.typ(d.Type)
		}
		if len(values) != len(names) {
			e.fail(d.Pos(), "%d names but %d values", len(names), len(values))
		}
		// The values are elaborated before the names come into scope.
		vals := make([]*kernel.Expr, len(values))
		tys := make([]*kernel.Expr, len(values))
		for i, v := range values {
			if ty != nil {
				vals[i], tys[i] = e.check(v, ty), ty
				continue
			}
			e.recovering(func() {
				vals[i], tys[i] = e.elab(v, nil)
			}, func() {
				tys[i] = e.freshType(v.Pos(), "an error")
				vals[i] = e.errorTerm(tys[i])
			})
		}
		for i, id := range names {
			x := kernel.NewLetFVar(id.Name, tys[i], vals[i])
			lets = append(lets, x)
			e.push(id.Name, x)
		}
	}
	t, ty := e.elab(b.Value, expected)
	e.pop(len(lets))
	return e.lamOver(lets, t), e.piOver(lets, ty)
}

// destructure elaborates "a, b := v; rest" as a switch with one case,
// {a, b}: rest (§5.10).
func (e *elab) destructure(d *syntax.Define, rest *syntax.Block, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	span := syntax.Span{From: d.Pos(), To: d.End()}
	var elems []syntax.Pattern
	for _, id := range d.Names {
		if id.Name == "_" {
			elems = append(elems, &syntax.WildPat{Span: syntax.Span{From: id.Pos(), To: id.End()}})
		} else {
			elems = append(elems, &syntax.NamePat{Span: syntax.Span{From: id.Pos(), To: id.End()}, Name: &syntax.Path{Parts: []*syntax.Ident{id}}})
		}
	}
	sw := &syntax.Switch{
		Span:       span,
		Scrutinees: d.Values,
		Clauses: []syntax.SwitchClause{&syntax.SwitchCase{
			Span: span,
			Alts: []*syntax.PatternRow{{Patterns: []syntax.Pattern{&syntax.AnonPat{Span: span, Elems: elems}}}},
			Body: rest,
		}},
	}
	return e.switchExpr(sw, expected)
}

// sorry elaborates sorry as SorryAx at the expected type, with a warning
// (§5.13).
func (e *elab) sorry(x *syntax.Sorry, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	if expected == nil {
		e.fail(x.Pos(), "cannot infer the type of sorry")
	}
	name := kernel.MkName(preludePath, "SorryAx")
	if _, ok := e.c.env.Lookup(name); !ok {
		e.fail(x.Pos(), "SorryAx is not declared")
	}
	l := e.sortOf(x, expected)
	e.c.warningf(x.Pos(), "declaration uses sorry")
	return kernel.App(kernel.Const(name, l), expected), expected
}

// untypedParams reports whether a signature has parameters without types.
func untypedParams(sig *syntax.Signature) bool {
	for _, p := range append(sig.Implicit, sig.Explicit...) {
		if p.Type == nil {
			return true
		}
	}
	return false
}
