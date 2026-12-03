package elab

import (
	"goproof/kernel"
	"goproof/syntax"
	"maps"
	"slices"
	"strings"
)

// Methods (§6.5). A method lives in the namespace of its receiver type's
// head, with the kernel name T.f in the declaring package.

// typeHeadName returns the name at the head of a type expression, as in
// List for List[A] or Vec[A](n), or "".
func typeHeadName(x syntax.Expr) string {
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
		case *syntax.Bracket:
			x = y.X
		case *syntax.Call:
			x = y.Fun
		case *syntax.Name:
			return y.Name
		case *syntax.Select:
			if n, ok := y.X.(*syntax.Name); ok {
				return n.Name + "." + y.Sel.Name
			}
			return ""
		case *syntax.Binary:
			// Operators that denote prelude types (§5.7).
			switch y.Op {
			case syntax.Eq:
				return "Eq"
			case syntax.And:
				return "And"
			case syntax.Or:
				return "Or"
			case syntax.Iff:
				return "Iff"
			}
			return ""
		default:
			return ""
		}
	}
}

// typeObject returns the type that the name n denotes, after unfolding
// aliases syntactically, or nil.
func (c *checker) typeObject(n string) *Object {
	for range 100 {
		obj := c.lookup(n)
		if pkg, sel, ok := strings.Cut(n, "."); ok {
			// pkg.T, a type of an imported package, or T.Aux, an
			// auxiliary type (§6.7.2).
			obj = nil
			if p := c.importNamed(pkg); p != nil && isExported(sel) {
				obj = p.Scope[sel]
			} else if t := c.typeObject(pkg); t != nil {
				obj = t.Members[sel]
			}
		}
		if obj == nil {
			return nil
		}
		switch obj.Kind {
		case ObjInductive, ObjStruct:
			return obj
		case ObjAlias:
			n = c.aliasHead(obj)
		case ObjAxiom:
			if c.sortAxiom(obj) {
				return obj
			}
			return nil
		default:
			return nil
		}
	}
	return nil
}

// sortAxiom reports whether obj is an axiom whose result is a sort, as
// axiom Point() Type: a type that methods can be declared on (§6.5).
func (c *checker) sortAxiom(obj *Object) bool {
	for _, d := range c.decls {
		if d.obj == obj {
			ad, ok := d.decl.(*syntax.AxiomDecl)
			return ok && ad.Recv == nil && isSortExpr(ad.Type)
		}
	}
	d, ok := c.env.Lookup(obj.KName)
	if !ok || d.Kind() != kernel.DAxiom {
		return false
	}
	t := d.Type()
	for t.Kind() == kernel.KPi {
		t = t.Body()
	}
	return t.Kind() == kernel.KSort
}

// isSortExpr reports whether x is syntactically a universe: Prop, Type,
// Type(u), or Sort(u).
func isSortExpr(x syntax.Expr) bool {
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
		case *syntax.Prop, *syntax.Type, *syntax.Sort:
			return true
		default:
			return false
		}
	}
}

// aliasHead returns the head name of the type an alias of this package
// stands for, or "".
func (c *checker) aliasHead(obj *Object) string {
	for _, d := range c.decls {
		if d.obj == obj {
			if td, ok := d.decl.(*syntax.TypeDecl); ok {
				if a, ok := td.Spec.(*syntax.Alias); ok {
					return typeHeadName(a.Type)
				}
			}
		}
	}
	return ""
}

// declareMethod declares a method of the type that recv names, once all
// types are declared.
func (c *checker) declareMethod(kind ObjKind, recv *syntax.Receiver, id *syntax.Ident) *Object {
	obj := &Object{Kind: kind, Name: id.Name, Pos: id.Pos()}
	f := c.file
	c.later = append(c.later, func() {
		c.file = f
		c.bindMethod(obj, recv, id)
	})
	return obj
}

func (c *checker) bindMethod(obj *Object, recv *syntax.Receiver, id *syntax.Ident) {
	t := c.typeObject(typeHeadName(recv.Type))
	if t == nil {
		t = c.auxReceiver(typeHeadName(recv.Type))
	}
	if t == nil {
		c.errorf(recv.Type.Pos(), "invalid receiver type %s: not a type of this package or the prelude", typeHeadName(recv.Type))
		obj.state = stateFailed
		return
	}
	obj.Parent = t
	obj.KName = kernel.MkName(c.pkg.Path, append(t.KName.Parts(), id.Name)...)
	if prev := c.ownMethod(t, id.Name); prev != nil {
		c.errorf(id.Pos(), "%s redeclared in %s", id.Name, t.Name).Notef(prev.Pos, "other declaration of %s", id.Name)
		obj.state = stateFailed
		return
	}
	if c.pkg.Methods == nil {
		c.pkg.Methods = map[*Object]map[string]*Object{}
	}
	if c.pkg.Methods[t] == nil {
		c.pkg.Methods[t] = map[string]*Object{}
	}
	c.pkg.Methods[t][id.Name] = obj
}

// ownMethod returns the member f of the type t, or its method f declared
// in this package or the prelude, or nil.
func (c *checker) ownMethod(t *Object, f string) *Object {
	if m := t.Members[f]; m != nil {
		return m
	}
	if m := c.pkg.Methods[t][f]; m != nil {
		return m
	}
	if u := c.conf.Universe; u != nil {
		return u.Methods[t][f]
	}
	return nil
}

// method returns the member or method f of the type t, or nil: a method
// of this package, of the prelude, or of an imported package (§6.5). If
// several are visible, it returns the first; methods reports them all.
func (c *checker) method(t *Object, f string) *Object {
	if m := c.ownMethod(t, f); m != nil {
		return m
	}
	for _, p := range c.importsInOrder() {
		if m := p.Methods[t][f]; m != nil {
			c.markUsed(p)
			return m
		}
	}
	return nil
}

// methods returns the methods f of the type t that are visible: declared
// in this package, the prelude, or an imported package.
func (c *checker) methods(t *Object, f string) []*Object {
	var out []*Object
	if m := c.pkg.Methods[t][f]; m != nil {
		out = append(out, m)
	}
	if u := c.conf.Universe; u != nil {
		if m := u.Methods[t][f]; m != nil {
			out = append(out, m)
		}
	}
	for _, p := range c.importsInOrder() {
		if m := p.Methods[t][f]; m != nil && isExported(f) {
			out = append(out, m)
		}
	}
	return out
}

// importsInOrder returns the imported packages, by import path.
func (c *checker) importsInOrder() []*Package {
	paths := slices.Sorted(maps.Keys(c.conf.Imports))
	var out []*Package
	for _, p := range paths {
		if pkg := c.conf.Imports[p]; pkg != nil {
			out = append(out, pkg)
		}
	}
	return out
}

// unambiguous reports an error at pos if several methods f of t are
// visible (§6.5).
func (e *elab) unambiguous(pos syntax.Pos, t *Object, f string) {
	ms := e.c.methods(t, f)
	if len(ms) < 2 || t.Members[f] != nil {
		return
	}
	var pkgs []string
	for _, m := range ms {
		pkgs = append(pkgs, m.KName.Pkg())
	}
	e.fail(pos, "ambiguous selector %s.%s: methods of %s in %s; qualify it as pkg.%s.%s", t.Name, f, t.Name, strings.Join(pkgs, " and "), t.Name, f)
}

// methodsNamed returns the methods named f of the package.
func (c *checker) methodsNamed(f string) []*Object {
	var out []*Object
	for _, d := range c.decls {
		if d.obj != nil && d.obj.Parent != nil && d.obj.Name == f && (d.obj.Kind == ObjFunc || d.obj.Kind == ObjTheorem || d.obj.Kind == ObjAxiom) {
			out = append(out, d.obj)
		}
	}
	return out
}

// autoBound returns the names in the bracket arguments of a receiver type
// that are not in scope: they become implicit parameters (§6.5).
func (e *elab) autoBound(t syntax.Expr, own []*syntax.ParamDecl) []*syntax.Ident {
	var out []*syntax.Ident
	seen := map[string]bool{}
	for _, p := range own {
		for _, id := range p.Names {
			seen[id.Name] = true
		}
	}
	var walk func(x syntax.Expr)
	walk = func(x syntax.Expr) {
		switch y := x.(type) {
		case *syntax.Paren:
			walk(y.X)
		case *syntax.Call:
			walk(y.Fun)
		case *syntax.Bracket:
			walk(y.X)
			for _, a := range y.Args {
				n, ok := a.Value.(*syntax.Name)
				if !ok || seen[n.Name] || e.local(n.Name) != nil || e.c.lookup(n.Name) != nil {
					continue
				}
				seen[n.Name] = true
				out = append(out, &syntax.Ident{NamePos: n.Pos(), Name: n.Name})
			}
		}
	}
	walk(t)
	return out
}

// receiverSignature elaborates the signature of a method: the auto-bound
// and bracket parameters, the receiver, and the other parameters.
func (e *elab) receiverSignature(recv *syntax.Receiver, implicit, explicit []*syntax.ParamDecl) []*kernel.Expr {
	auto := e.autoBound(recv.Type, implicit)
	var ps []*syntax.ParamDecl
	for _, id := range auto {
		ps = append(ps, &syntax.ParamDecl{Names: []*syntax.Ident{id}})
	}
	e.noDuplicates(ps, implicit, []*syntax.ParamDecl{{Names: []*syntax.Ident{recv.Name}}}, explicit)
	e.noShadow(ps)
	e.noShadow(implicit)
	e.noShadow(explicit)
	e.noShadow([]*syntax.ParamDecl{{Names: []*syntax.Ident{recv.Name}}})
	xs := e.params(ps, kernel.BImplicit, nil)
	xs = append(xs, e.params(implicit, kernel.BImplicit, nil)...)
	xs = append(xs, e.params([]*syntax.ParamDecl{{Names: []*syntax.Ident{recv.Name}, Type: recv.Type}}, kernel.BDefault, nil)...)
	return append(xs, e.params(explicit, kernel.BDefault, nil)...)
}

// auxReceiver returns the object of T.X, an auxiliary type that a nested
// inductive type T of this package will have once its group is checked
// (§6.7.2), or nil. declareAux adopts it.
func (c *checker) auxReceiver(n string) *Object {
	tn, x, ok := strings.Cut(n, ".")
	if !ok || strings.Contains(x, ".") {
		return nil
	}
	t := c.typeObject(tn)
	if t == nil || t.Kind != ObjInductive || t.KName.Pkg() != c.pkg.Path || t.Members[x] != nil {
		return nil
	}
	kn := t.KName.Append(x)
	if c.auxPending == nil {
		c.auxPending = map[kernel.Name]*Object{}
	}
	if a := c.auxPending[kn]; a != nil {
		return a
	}
	a := &Object{Kind: ObjInductive, Name: x, KName: kn, Pos: t.Pos, Parent: t}
	c.auxPending[kn] = a
	return a
}
