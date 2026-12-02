package elab

import (
	"slices"
	"strconv"

	"goproof/kernel"
	"goproof/syntax"
)

// Nested inductive types (§6.7.2). A nested occurrence is an application
// of another inductive type to arguments that mention the group's types,
// as List[Tree[A]] in a field of Tree. Each distinct occurrence becomes an
// auxiliary type of the group, so that the kernel sees a mutual group.

// occurrence is a nested occurrence: the inductive type ind at levels ls,
// applied to the parameters params, which mention the group.
type occurrence struct {
	ind    kernel.Name
	ls     []*kernel.Level
	params []*kernel.Expr
	ni     int // the number of indices of ind
}

func (o *occurrence) term() *kernel.Expr {
	return kernel.App(kernel.Const(o.ind, o.ls...), o.params...)
}

// nested finds the nested occurrences in terms whose group types are the
// locals with the IDs in group.
type nested struct {
	e     *elab
	group map[uint64]bool
	occs  []*occurrence
}

// occurrenceAt returns the occurrence that x is, or nil. It fails on an
// occurrence that is not supported.
func (n *nested) occurrenceAt(pos syntax.Pos, x *kernel.Expr) *occurrence {
	f, args := kernel.AppArgs(x)
	if f.Kind() != kernel.KConst || !mentionsAny(x, n.group) {
		return nil
	}
	d, ok := n.e.c.env.Lookup(f.ConstName())
	if !ok {
		return nil
	}
	ii, ok := d.Inductive()
	if !ok || len(args) != ii.NumParams+ii.NumIndices {
		return nil
	}
	name := f.ConstName().Last()
	if !x.HasLooseBVars() {
		name = n.e.str(x)
	}
	for _, a := range args[ii.NumParams:] {
		if mentionsAny(a, n.group) {
			n.e.fail(pos, "nested occurrence %s is not supported: the group's types are in an index of %s", name, f.ConstName().Last())
		}
	}
	for _, a := range args[:ii.NumParams] {
		if a.HasLooseBVars() {
			n.e.fail(pos, "nested occurrence %s is not supported: it mentions a bound variable", name)
		}
	}
	rd, _ := n.e.c.env.Lookup(f.ConstName().Append("Rec"))
	if len(rd.LevelParams()) == len(d.LevelParams()) {
		n.e.fail(pos, "nested occurrence %s is not supported: %s eliminates only into Prop", name, f.ConstName().Last())
	}
	o := &occurrence{ind: f.ConstName(), ls: f.Levels(), params: args[:ii.NumParams], ni: ii.NumIndices}
	for _, p := range n.occs {
		if kernel.Equal(p.term(), o.term()) {
			return p
		}
	}
	n.occs = append(n.occs, o)
	return o
}

// scan records the nested occurrences in t, outermost first, and
// returns them.
func (n *nested) scan(pos syntax.Pos, t *kernel.Expr) []*occurrence {
	var out []*occurrence
	forEachExpr(t, func(x *kernel.Expr) bool {
		if o := n.occurrenceAt(pos, x); o != nil {
			if !slices.Contains(out, o) {
				out = append(out, o)
			}
			return false
		}
		return x.HasFVar()
	})
	return out
}

// fieldTypes returns the field types of a constructor type whose
// parameters are instantiated, and its result type. They may have loose
// bound variables, for the earlier fields.
func fieldTypes(t *kernel.Expr) ([]*kernel.Expr, *kernel.Expr) {
	var fs []*kernel.Expr
	for t.Kind() == kernel.KPi {
		fs = append(fs, t.Type())
		t = t.Body()
	}
	return fs, t
}

// checkNested finds the nested occurrences in the constructors of types,
// whose parameters are params, and reports those that are not supported.
func (e *elab) checkNested(types []*indType, params []*kernel.Expr, pos map[kernel.Name]syntax.Pos) *nested {
	n := &nested{e: e, group: map[uint64]bool{}}
	for _, t := range types {
		n.group[t.fvar.ID()] = true
	}
	for _, t := range types {
		for _, ct := range t.ctors {
			p := pos[ct.Name]
			fs, res := fieldTypes(instantiatePis(e.instantiate(ct.Type), params))
			for _, f := range fs {
				n.scan(p, f)
			}
			if occs := n.scan(p, res); len(occs) > 0 {
				e.fail(p, "nested occurrence %s is not supported: it is in an index of %s", e.str(occs[0].term()), t.obj.Name)
			}
		}
	}
	if nestedHook != nil {
		nestedHook(e, n.occs)
	}
	return n
}

// nestedHook, if set, sees the nested occurrences of each group. For tests.
var nestedHook func(e *elab, occs []*occurrence)

// auxType is the auxiliary type that stands for an occurrence.
type auxType struct {
	occ   *occurrence
	name  string // in the namespace of the group's first type
	kname kernel.Name
	fvar  *kernel.Expr // stands for it in the constructors
	ctors []kernel.Ctor
	typ   *kernel.Expr

	occTerm *kernel.Expr // λ(params). the occurrence, once added
}

// translate replaces the nested occurrences in the constructors of types
// by auxiliary types, whose constructors are those of the occurrences'
// types, translated in turn. The group's types and the auxiliary ones are
// in Sort(level).
func (n *nested) translate(types []*indType, params []*kernel.Expr, level *kernel.Level, pos syntax.Pos) []*auxType {
	e := n.e
	first := types[0].obj
	taken := map[string]bool{}
	for name := range first.Members {
		taken[name] = true
	}
	for name := range e.c.pkg.Methods[first] {
		taken[name] = true
	}
	var auxs []*auxType
	byOcc := map[*occurrence]*auxType{}
	auxOf := func(o *occurrence) *auxType {
		if a := byOcc[o]; a != nil {
			return a
		}
		name := o.ind.Last()
		for k := 2; taken[name]; k++ {
			name = o.ind.Last() + strconv.Itoa(k)
		}
		taken[name] = true
		d, _ := e.c.env.Lookup(o.ind)
		it := instantiatePis(kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), o.ls), o.params)
		is, _ := open(it, -1)
		typ := kernel.PiOver(params, kernel.PiOver(is, kernel.Sort(level)))
		a := &auxType{occ: o, name: name, kname: first.KName.Append(name), typ: typ}
		a.fvar = kernel.NewLocal(first.Name+"."+name, kernel.BDefault, typ)
		byOcc[o] = a
		auxs = append(auxs, a)
		return a
	}
	rewrite := func(t *kernel.Expr) *kernel.Expr {
		return mapExpr(t, map[*kernel.Expr]*kernel.Expr{}, func(x *kernel.Expr) *kernel.Expr {
			o := n.occurrenceAt(pos, x)
			if o == nil {
				return nil
			}
			_, args := kernel.AppArgs(x)
			return kernel.App(auxOf(o).fvar, append(slices.Clone(params), args[len(o.params):]...)...)
		}, nil)
	}
	for _, t := range types {
		for i, ct := range t.ctors {
			t.ctors[i].Type = kernel.PiOver(params, rewrite(instantiatePis(e.instantiate(ct.Type), params)))
		}
	}
	for i := 0; i < len(auxs); i++ {
		a := auxs[i]
		d, _ := e.c.env.Lookup(a.occ.ind)
		ii, _ := d.Inductive()
		for _, c := range ii.Ctors {
			cd, _ := e.c.env.Lookup(c)
			ct := instantiatePis(kernel.InstantiateLevelParams(cd.Type(), cd.LevelParams(), a.occ.ls), a.occ.params)
			a.ctors = append(a.ctors, kernel.Ctor{Name: a.kname.Append(c.Last()), Type: kernel.PiOver(params, rewrite(ct))})
		}
	}
	return auxs
}

// declareAux declares the auxiliary types of a group in the namespace of
// its first type, with their constructors and eliminators.
func (c *checker) declareAux(first *Object, auxs []*auxType) []*Object {
	var objs []*Object
	for _, a := range auxs {
		id := &syntax.Ident{NamePos: first.Pos, Name: a.name}
		obj := c.member(first, ObjInductive, id)
		if p := c.auxPending[obj.KName]; p != nil {
			// Receivers named it already: adopt their object.
			first.Members[a.name] = p
			obj = p
			delete(c.auxPending, obj.KName)
		}
		obj.state = stateDone
		for _, ct := range a.ctors {
			m := c.member(obj, ObjCtor, &syntax.Ident{NamePos: first.Pos, Name: ct.Name.Last()})
			m.state = stateDone
		}
		c.member(obj, ObjRec, &syntax.Ident{NamePos: first.Pos, Name: "Rec"}).state = stateDone
		c.reserveDerived(obj)
		for n, m := range c.pkg.Methods[obj] {
			if obj.Members[n] != nil {
				c.errorf(m.Pos, "%s redeclared in %s: it is a member of the auxiliary type", n, first.Name+"."+obj.Name)
				m.state = stateFailed
			}
		}
		c.pkg.Nested[a.kname] = a.occTerm
		objs = append(objs, obj)
	}
	return objs
}
