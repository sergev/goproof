package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// ObjKind is the kind of a named object.
type ObjKind uint8

const (
	ObjFunc ObjKind = iota
	ObjTheorem
	ObjAxiom
	ObjAlias
	ObjInductive
	ObjStruct
	ObjInterface
	ObjInstance
	ObjCtor
	ObjRec
	ObjField
	ObjVar
)

var objKindNames = [...]string{
	ObjFunc: "function", ObjTheorem: "theorem", ObjAxiom: "axiom", ObjAlias: "type",
	ObjInductive: "type", ObjStruct: "type", ObjInterface: "interface",
	ObjInstance: "instance", ObjCtor: "constructor", ObjRec: "eliminator", ObjField: "field",
	ObjVar: "variable",
}

func (k ObjKind) String() string { return objKindNames[k] }

// objState tracks the elaboration of an object.
type objState uint8

const (
	statePending objState = iota
	stateDone
	stateFailed // reported; uses are skipped silently
)

// Object is a named entity of a package: a top-level declaration, or a
// member of a type's namespace.
type Object struct {
	Kind    ObjKind
	Name    string
	KName   kernel.Name // the kernel constant; for a field, its structure
	Pos     syntax.Pos
	Members map[string]*Object // namespace: constructors, eliminator, fields
	Parent  *Object            // for members
	Index   int                // for fields: position among the fields
	Var     *variable          // for variables
	parents []parentInfo       // for structures: the embedded ones

	class      bool      // a structure that is an interface (§6.7.4)
	memberObjs []*Object // its own members, in order

	state     objState
	recursive bool // compiled by recursion (§6.9)
	wf        bool // by well-founded recursion
	noUnfold  bool // its case tree has a split that the equations cannot state

	loc *location // of an object restored from a view
}

// variable is a package-level variable (§6.4), in scope in its file from
// its declaration on.
type variable struct {
	obj   *Object
	id    *syntax.Ident
	typ   syntax.Expr // nil for a level variable
	bi    kernel.BinderInfo
	level bool
	info  *declInfo
}

// collect declares the top-level declarations and their namespaces in the
// package block, and checks their attributes.
func (c *checker) collect() {
	for _, f := range c.files {
		c.file = f
		c.collectImports(f)
		var vars []*variable // in scope, in order
		for _, d := range f.Decls {
			if v, ok := d.(*syntax.VarDecl); ok {
				c.checkAttrs(d)
				vars = c.collectVars(f, v, vars)
				continue
			}
			c.collectDecl(f, d, vars)
		}
	}
	for _, f := range c.later {
		f()
	}
	c.later = nil
}

// collectVars declares the variables of a var declaration, after those
// already in scope, and returns them all.
func (c *checker) collectVars(f *syntax.SourceFile, d *syntax.VarDecl, vars []*variable) []*variable {
	add := func(id *syntax.Ident, typ syntax.Expr, bi kernel.BinderInfo, level bool) {
		obj := &Object{Kind: ObjVar, Name: id.Name, Pos: id.Pos()}
		v := &variable{obj: obj, id: id, typ: typ, bi: bi, level: level}
		obj.Var = v
		for _, w := range vars {
			if w.id.Name == id.Name {
				c.errorf(id.Pos(), "variable %s redeclared", id.Name).Notef(w.id.Pos(), "other declaration of %s", id.Name)
				obj.state = stateFailed
			}
		}
		if id.Name == "_" {
			c.errorf(id.Pos(), "cannot declare _")
			obj.state = stateFailed
		}
		v.info = &declInfo{decl: d, file: f, obj: obj, vars: slices.Clone(vars)}
		c.decls = append(c.decls, v.info)
		vars = append(vars, v)
	}
	for _, spec := range d.Specs {
		switch spec := spec.(type) {
		case *syntax.ExplicitVar:
			for _, id := range spec.Names {
				add(id, spec.Type, kernel.BDefault, false)
			}
		case *syntax.ImplicitVar:
			for _, p := range spec.Params {
				for _, id := range p.Names {
					add(id, p.Type, kernel.BImplicit, p.Level)
				}
			}
		}
	}
	return vars
}

func (c *checker) collectDecl(f *syntax.SourceFile, d syntax.Decl, vars []*variable) {
	c.checkAttrs(d)
	var obj *Object
	switch d := d.(type) {
	case *syntax.BadDecl:
		return
	case *syntax.Directive:
		c.decls = append(c.decls, &declInfo{decl: d, file: f, vars: vars})
		return
	case *syntax.FuncDecl:
		if d.Recv != nil {
			obj = c.declareMethod(ObjFunc, d.Recv, d.Name)
		} else {
			obj = c.declare(ObjFunc, d.Name)
		}
	case *syntax.TheoremDecl:
		if d.Recv != nil {
			obj = c.declareMethod(ObjTheorem, d.Recv, d.Name)
		} else {
			obj = c.declare(ObjTheorem, d.Name)
		}
	case *syntax.AxiomDecl:
		if d.Recv != nil {
			obj = c.declareMethod(ObjAxiom, d.Recv, d.Name)
		} else {
			obj = c.declare(ObjAxiom, d.Name)
		}
	case *syntax.InstanceDecl:
		obj = c.declare(ObjInstance, d.Name)
	case *syntax.TypeDecl:
		obj = c.collectType(d)
	}
	if obj != nil {
		c.decls = append(c.decls, &declInfo{decl: d, file: f, obj: obj, vars: vars})
	}
}

// collectType declares a type and its namespace.
func (c *checker) collectType(d *syntax.TypeDecl) *Object {
	switch spec := d.Spec.(type) {
	case *syntax.Alias:
		return c.declare(ObjAlias, d.Name)
	case *syntax.Interface:
		return c.collectInterface(d, spec)
	case *syntax.Inductive:
		obj := c.declare(ObjInductive, d.Name)
		obj.class = hasAttr(d, "class")
		for _, ct := range spec.Ctors {
			c.member(obj, ObjCtor, ct.Name)
		}
		c.member(obj, ObjRec, &syntax.Ident{NamePos: d.Name.Pos(), Name: "Rec"})
		c.reserveDerived(obj)
		return obj
	case *syntax.Struct:
		obj := c.declare(ObjStruct, d.Name)
		c.member(obj, ObjCtor, &syntax.Ident{NamePos: d.Name.Pos(), Name: "Mk"})
		c.member(obj, ObjRec, &syntax.Ident{NamePos: d.Name.Pos(), Name: "Rec"})
		c.reserveDerived(obj)
		i := 0
		for _, fd := range spec.Fields {
			switch fd := fd.(type) {
			case *syntax.EmbeddedField:
				// Its field, if stored, is found after elaboration.
			case *syntax.NamedField:
				for _, n := range fd.Names {
					m := c.member(obj, ObjField, n)
					m.KName = obj.KName
					m.Index = i
					i++
				}
			}
		}
		return obj
	}
	return nil
}

// declare adds a top-level object to the package block.
func (c *checker) declare(kind ObjKind, id *syntax.Ident) *Object {
	obj := &Object{Kind: kind, Name: id.Name, KName: kernel.MkName(c.pkg.Path, id.Name), Pos: id.Pos()}
	if id.Name == "_" {
		c.errorf(id.Pos(), "cannot declare _")
		obj.state = stateFailed
		return obj
	}
	if prev := c.pkg.Scope[id.Name]; prev != nil {
		c.errorf(id.Pos(), "%s redeclared in this package", id.Name).
			Notef(prev.Pos, "other declaration of %s", id.Name)
		obj.state = stateFailed
		return obj
	}
	c.pkg.Scope[id.Name] = obj
	return obj
}

// member adds an object to the namespace of a type.
func (c *checker) member(parent *Object, kind ObjKind, id *syntax.Ident) *Object {
	obj := &Object{Kind: kind, Name: id.Name, KName: parent.KName.Append(id.Name), Pos: id.Pos(), Parent: parent}
	if parent.Members == nil {
		parent.Members = map[string]*Object{}
	}
	if prev := parent.Members[id.Name]; prev != nil {
		c.errorf(id.Pos(), "%s redeclared in %s", id.Name, parent.Name).
			Notef(prev.Pos, "other declaration of %s", id.Name)
		parent.state = stateFailed
		return obj
	}
	parent.Members[id.Name] = obj
	return obj
}

func isInductiveDecl(d *syntax.TypeDecl) bool {
	_, ok := d.Spec.(*syntax.Inductive)
	return ok
}

// isInductiveTypeDecl reports whether d declares an inductive type.
func isInductiveTypeDecl(d syntax.Decl) bool {
	td, ok := d.(*syntax.TypeDecl)
	return ok && isInductiveDecl(td)
}

// hasAttr reports whether d has the attribute name.
func hasAttr(d syntax.Decl, name string) bool {
	for _, a := range d.Common().Attrs {
		if a.Name.Name == name {
			return true
		}
	}
	return false
}

// checkAttrs checks the attributes of a declaration (§6.10).
func (c *checker) checkAttrs(d syntax.Decl) {
	for _, a := range d.Common().Attrs {
		switch a.Name.Name {
		case "simp":
			if _, ok := d.(*syntax.TheoremDecl); !ok {
				c.errorf(a.Pos(), "@simp applies only to theorems")
			} else if len(a.Args) > 0 {
				c.errorf(a.Pos(), "@simp takes no arguments")
			}
		case "auto":
			if _, ok := d.(*syntax.TheoremDecl); !ok && !isInductiveTypeDecl(d) {
				c.errorf(a.Pos(), "@auto applies only to theorems and inductive types")
			} else if len(a.Args) > 0 {
				c.errorf(a.Pos(), "@auto takes no arguments")
			}
		case "forward":
			switch d.(type) {
			case *syntax.TheoremDecl, *syntax.AxiomDecl:
				if len(a.Args) > 0 {
					c.errorf(a.Pos(), "@forward takes no arguments")
				}
			default:
				c.errorf(a.Pos(), "@forward applies only to theorems and axioms")
			}
		case "class":
			if td, ok := d.(*syntax.TypeDecl); !ok || !isInductiveDecl(td) {
				c.errorf(a.Pos(), "@class applies only to inductive types")
			} else if len(a.Args) > 0 {
				c.errorf(a.Pos(), "@class takes no arguments")
			}
		case "priority":
			if _, ok := d.(*syntax.InstanceDecl); !ok {
				c.errorf(a.Pos(), "@priority applies only to instances")
			} else if len(a.Args) != 1 {
				c.errorf(a.Pos(), "@priority takes one argument")
			} else if _, ok := a.Args[0].(*syntax.IntLit); !ok {
				c.errorf(a.Args[0].Pos(), "@priority takes an integer literal")
			}
		case "derive":
			c.checkDerive(a, d)
		default:
			c.errorf(a.Pos(), "unknown attribute @%s", a.Name.Name)
		}
	}
}
