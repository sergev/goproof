package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// Classes (§6.7.4). An interface is a structure marked as a class. Each of
// its own members m is a package-level name, and I.m: a definition that
// takes the interface's parameters, implicitly, and an instance, which is
// instance-implicit, and projects m from it.

// interfaceStruct returns the structure that an interface stands for: a
// member m(params) R is a field m of type func(params) R.
func interfaceStruct(spec *syntax.Interface) *syntax.Struct {
	s := &syntax.Struct{Span: spec.Span, Universe: spec.Universe}
	for _, m := range spec.Members {
		switch m := m.(type) {
		case *syntax.Method:
			ft := &syntax.FuncType{Span: syntax.Span{From: m.Pos(), To: m.End()}, Sig: m.Sig, Result: m.Result}
			s.Fields = append(s.Fields, &syntax.NamedField{Span: syntax.Span{From: m.Pos(), To: m.End()}, Names: []*syntax.Ident{m.Name}, Type: ft})
		case *syntax.FieldMember:
			s.Fields = append(s.Fields, m.Field)
		}
	}
	return s
}

// memberNames returns the names of an interface's own members.
func memberNames(spec *syntax.Interface) []*syntax.Ident {
	var out []*syntax.Ident
	for _, m := range spec.Members {
		switch m := m.(type) {
		case *syntax.Method:
			out = append(out, m.Name)
		case *syntax.FieldMember:
			if f, ok := m.Field.(*syntax.NamedField); ok {
				out = append(out, f.Names...)
			}
		}
	}
	return out
}

// collectInterface declares an interface, its namespace, and its members
// in the package block.
func (c *checker) collectInterface(d *syntax.TypeDecl, spec *syntax.Interface) *Object {
	obj := c.collectType(&syntax.TypeDecl{DeclCommon: d.DeclCommon, Name: d.Name, Params: d.Params, Spec: interfaceStruct(spec)})
	obj.class = true
	for _, id := range memberNames(spec) {
		m := &Object{Kind: ObjFunc, Name: id.Name, KName: obj.KName.Append(id.Name), Pos: id.Pos(), Parent: obj}
		if prev := c.pkg.Scope[id.Name]; prev != nil {
			who := "this package"
			if prev.Parent != nil && prev.Parent.class {
				who = "interface " + prev.Parent.Name
			}
			c.errorf(id.Pos(), "%s already declared by %s", id.Name, who).Notef(prev.Pos, "other declaration of %s", id.Name)
			obj.state = stateFailed
			continue
		}
		c.pkg.Scope[id.Name] = m
		obj.Members[id.Name] = m
		obj.memberObjs = append(obj.memberObjs, m)
	}
	return obj
}

// isClass reports whether the type t is a class applied to arguments, and
// returns the class.
func (e *elab) classOf(t *kernel.Expr) *Object {
	f, _ := kernel.AppArgs(e.whnf(syntax.NoPos, t))
	if f.Kind() != kernel.KConst {
		return nil
	}
	if obj := e.c.object(f.ConstName()); obj != nil && obj.class {
		return obj
	}
	return nil
}

// addMembers adds the definitions of the members of a class just added:
// I.m := λ[params][inst I(params)]. inst.m. params are the class's
// parameters, as locals.
func (e *elab) addClassMembers(t *indType, lps []string, params []*kernel.Expr) {
	c := e.c
	obj := t.obj
	ls := make([]*kernel.Level, len(lps))
	for i, p := range lps {
		ls[i] = kernel.LParam(p)
	}
	d, _ := c.env.Lookup(obj.KName)
	ii, _ := d.Inductive()
	var implicit []*kernel.Expr
	for i, p := range params {
		ty := kernel.Instantiate(kernel.Abstract(p.Type(), params[:i]...), implicit...)
		implicit = append(implicit, kernel.NewLocal(p.Name(), kernel.BImplicit, ty))
	}
	inst := kernel.NewLocal("inst", kernel.BInstImplicit, kernel.App(kernel.Const(obj.KName, ls...), implicit...))
	_ = ii
	for _, m := range obj.memberObjs {
		i := e.fieldIndex(ii, m.Name)
		if i < 0 {
			continue
		}
		val := kernel.Proj(obj.KName, i, inst)
		ty := e.foldMembers(e.inferType(m.Pos, val))
		bs := append(implicit, inst)
		bs = bs[:len(bs):len(bs)]
		e.add(m.Pos, c.env.AddDefinition(m.KName, lps, kernel.PiOver(bs, ty), kernel.LamOver(bs, val)))
		m.state = stateDone
	}
}

// foldMembers replaces in t the projections of instances onto members of
// classes, as inst.op, by the members, as Semigroup.op[M](inst), so that a
// law states its members as users write them.
func (e *elab) foldMembers(t *kernel.Expr) *kernel.Expr {
	c := e.c
	return mapExpr(t, map[*kernel.Expr]*kernel.Expr{}, func(s *kernel.Expr) *kernel.Expr {
		if s.Kind() != kernel.KProj || s.Arg().HasLooseBVars() {
			return nil
		}
		cls := c.object(s.ConstName())
		if cls == nil || !cls.class {
			return nil
		}
		d, _ := c.env.Lookup(cls.KName)
		ii, _ := d.Inductive()
		for _, m := range cls.memberObjs {
			if e.fieldIndex(ii, m.Name) != s.Index() {
				continue
			}
			if _, ok := c.env.Lookup(m.KName); !ok {
				return nil
			}
			h, ps := kernel.AppArgs(e.whnf(syntax.NoPos, e.inferType(syntax.NoPos, s.Arg())))
			return kernel.App(kernel.Const(m.KName, h.Levels()...), append(ps, s.Arg())...)
		}
		return nil
	}, nil)
}

// instanceParams returns the locals of a bracket parameter name of type
// t: one instance-implicit local if t is a class applied to arguments;
// with the shorthand [M Monoid], where t is a class of one parameter, M
// and an instance of Monoid[M] (§5.3); otherwise one implicit local.
func (e *elab) instanceParams(name string, t *kernel.Expr, x syntax.Expr) []*kernel.Expr {
	t = e.instantiate(t)
	if e.classOf(t) != nil {
		// The shorthand: a class named alone, whose one parameter was
		// inserted as a metavariable.
		f, args := kernel.AppArgs(t)
		if isBareName(x) && len(args) == 1 && e.metaOf(args[0]) != nil {
			p := kernel.NewLocal(name, kernel.BImplicit, e.instantiate(args[0].Type()))
			e.assign(e.metaOf(args[0]), p)
			inst := kernel.NewLocal("_", kernel.BInstImplicit, kernel.App(f, p))
			return []*kernel.Expr{p, inst}
		}
		return []*kernel.Expr{kernel.NewLocal(name, kernel.BInstImplicit, t)}
	}
	return []*kernel.Expr{kernel.NewLocal(name, kernel.BImplicit, t)}
}

// isBareName reports whether x is a name or a qualified name, without
// arguments.
func isBareName(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Name:
		return true
	case *syntax.Select:
		return isBareName(x.X)
	}
	return false
}

// mentionsOutside reports whether t mentions a local of vars outside need.
func mentionsOutside(t *kernel.Expr, need map[uint64]bool, vars []*kernel.Expr) bool {
	ids := map[uint64]bool{}
	for _, v := range vars {
		if !need[v.ID()] {
			ids[v.ID()] = true
		}
	}
	return mentionsAny(t, ids)
}

// unfoldMember returns the implementation that a class member applied to
// an instance stands for, as Int.Add(a, b) for a + b on Int, or nil. It
// unfolds the member and the instance, and no further.
func (e *elab) unfoldMember(t *kernel.Expr) *kernel.Expr {
	f, args := kernel.AppArgs(t)
	if f.Kind() != kernel.KConst {
		return nil
	}
	m := e.c.object(f.ConstName())
	if m == nil || m.Parent == nil || !m.Parent.class || !slices.Contains(m.Parent.memberObjs, m) {
		return nil
	}
	// The member's parameters: the class's, then the instance.
	d, ok := e.c.env.Lookup(f.ConstName())
	if !ok {
		return nil
	}
	n := 0
	for ty := d.Type(); ty.Kind() == kernel.KPi && ty.Info() != kernel.BDefault; ty = ty.Body() {
		n++
	}
	if len(args) < n {
		return nil
	}
	inst := args[n-1]
	for range 4 {
		h, _ := kernel.AppArgs(inst)
		if h.Kind() != kernel.KConst {
			break
		}
		if hd, ok := e.c.env.Lookup(h.ConstName()); ok {
			if _, isCtor := hd.Ctor(); isCtor {
				break
			}
		}
		u, err := e.tc.Unfold(inst)
		if err != nil || u == inst {
			return nil
		}
		inst = betaAll(u)
	}
	h, iargs := kernel.AppArgs(inst)
	if h.Kind() != kernel.KConst {
		return nil
	}
	hd, ok := e.c.env.Lookup(h.ConstName())
	if !ok {
		return nil
	}
	ci, isCtor := hd.Ctor()
	if !isCtor {
		return nil
	}
	cd, _ := e.c.env.Lookup(m.Parent.KName)
	ii, _ := cd.Inductive()
	i := e.fieldIndex(ii, m.Name)
	if i < 0 || ci.NumParams+i >= len(iargs) {
		return nil
	}
	return betaAll(kernel.App(iargs[ci.NumParams+i], args[n:]...))
}
