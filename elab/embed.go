package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// Embedding (§6.7.3). A structure embeds another by a field named after
// the embedded type, whose fields are promoted. A structure reached along
// several embedding paths is stored once: an embedded structure whose
// ancestors overlap those already stored contributes only its other
// fields, and becomes a virtual parent, which a generated definition S.P
// rebuilds from the fields.

// parentInfo is a direct parent of a structure: an embedded field.
type parentInfo struct {
	Name   string      // the field, or the member S.Name that rebuilds it
	Type   kernel.Name // the embedded structure
	Stored bool        // a field, not rebuilt
}

// ancestor is a structure reachable from a value by embedding.
type ancestor struct {
	typ  *kernel.Expr // its type, as P[args]
	term *kernel.Expr // the value of it, from the value
}

// structOf returns the structure object at the head of the type t, or nil.
func (e *elab) structOf(pos syntax.Pos, t *kernel.Expr) (*Object, *kernel.Expr, []*kernel.Expr) {
	f, args := kernel.AppArgs(e.whnf(pos, t))
	if f.Kind() != kernel.KConst {
		return nil, nil, nil
	}
	obj := e.c.object(f.ConstName())
	if obj == nil || obj.Kind != ObjStruct {
		return nil, nil, nil
	}
	return obj, f, args
}

// ancestors returns the structures that the value v of type t embeds,
// directly or not, each once.
func (e *elab) ancestors(pos syntax.Pos, t, v *kernel.Expr) []ancestor {
	var out []ancestor
	var walk func(t, v *kernel.Expr)
	walk = func(t, v *kernel.Expr) {
		obj, f, args := e.structOf(pos, t)
		if obj == nil {
			return
		}
		d, _ := e.c.env.Lookup(f.ConstName())
		ii, _ := d.Inductive()
		for _, p := range obj.parents {
			var term *kernel.Expr
			if p.Stored {
				i := e.fieldIndex(ii, p.Name)
				if i < 0 {
					continue
				}
				term = kernel.Proj(f.ConstName(), i, v)
			} else {
				term = kernel.App(kernel.Const(f.ConstName().Append(p.Name), f.Levels()...), append(slices.Clone(args[:ii.NumParams]), v)...)
			}
			pt := e.whnf(pos, e.inferType(pos, term))
			if slices.ContainsFunc(out, func(a ancestor) bool { return e.isDefEq(pos, a.typ, pt) }) {
				continue
			}
			out = append(out, ancestor{pt, term})
			walk(pt, term)
		}
	}
	walk(t, v)
	return out
}

// structField is a field of a structure value: its name and its value.
type structField struct {
	name string
	term *kernel.Expr
}

// ownFields returns the fields of the structure value v of type t that
// are not embedded parents.
func (e *elab) ownFields(pos syntax.Pos, t, v *kernel.Expr) []structField {
	obj, f, _ := e.structOf(pos, t)
	if obj == nil {
		return nil
	}
	d, _ := e.c.env.Lookup(f.ConstName())
	ii, _ := d.Inductive()
	c, _ := e.c.env.Lookup(ii.Ctors[0])
	var out []structField
	i := 0
	for ct := c.Type(); ct.Kind() == kernel.KPi; ct = ct.Body() {
		if i >= ii.NumParams {
			k := i - ii.NumParams
			name := ct.Name()
			if !slices.ContainsFunc(obj.parents, func(p parentInfo) bool { return p.Stored && p.Name == name }) {
				out = append(out, structField{name, kernel.Proj(f.ConstName(), k, v)})
			}
		}
		i++
	}
	return out
}

// promoted returns x.name for a field of an ancestor of the structure
// value v of type t, or nil.
func (e *elab) promoted(pos syntax.Pos, t, v *kernel.Expr, name string) *kernel.Expr {
	as := e.ancestors(pos, t, v)
	for _, a := range as {
		if obj, _, _ := e.structOf(pos, a.typ); obj != nil && obj.Name == name {
			return a.term
		}
	}
	for _, a := range as {
		for _, f := range e.ownFields(pos, a.typ, a.term) {
			if f.name == name {
				return f.term
			}
		}
	}
	return nil
}

// virtualParent is a merged parent of a structure being declared: the
// term that rebuilds it from the fields.
type virtualParent struct {
	name string
	typ  *kernel.Expr // P[args]
	term *kernel.Expr // over the fields
}

// structFields elaborates the fields of the structure t, with embedding.
// It returns the constructor's fields, as locals, the parents, and the
// virtual parents' terms over the fields.
func (e *elab) structFields(t *indType, spec *syntax.Struct) ([]*kernel.Expr, []parentInfo, []virtualParent) {
	var own []*kernel.Expr
	var lets, vals []*kernel.Expr // promoted names, in scope
	var avail []ancestor
	var parents []parentInfo
	var virtuals []virtualParent
	pushed := 0
	owner := map[string]string{} // a field name, and the structure it comes from
	claim := func(_ syntax.Pos, name, from string) {
		if prev, ok := owner[name]; ok && prev != from {
			e.fail(t.decl.Name.Pos(), "%s is a field of both %s and %s", name, prev, from)
		}
		owner[name] = from
	}
	addField := func(pos syntax.Pos, name string, ty *kernel.Expr, from string) *kernel.Expr {
		claim(pos, name, from)
		x := kernel.NewLocal(name, kernel.BDefault, ty)
		own = append(own, x)
		e.push(name, x)
		pushed++
		return x
	}
	promote := func(pos syntax.Pos, as []ancestor) {
		for _, a := range as {
			obj, _, _ := e.structOf(pos, a.typ)
			for _, f := range e.ownFields(pos, a.typ, a.term) {
				name := f.name
				claim(pos, name, obj.Name)
				if e.local(name) != nil {
					continue
				}
				l := kernel.NewLetFVar(name, e.inferType(pos, f.term), f.term)
				lets, vals = append(lets, l), append(vals, f.term)
				e.push(name, l)
				pushed++
			}
		}
	}
	find := func(pos syntax.Pos, ty *kernel.Expr) *kernel.Expr {
		for _, a := range avail {
			if e.isDefEq(pos, a.typ, ty) {
				return a.term
			}
		}
		return nil
	}
	// merge builds a value of the structure type ty from what is stored,
	// and new fields for the rest.
	var merge func(pos syntax.Pos, ty *kernel.Expr) *kernel.Expr
	merge = func(pos syntax.Pos, ty *kernel.Expr) *kernel.Expr {
		if v := find(pos, ty); v != nil {
			return v
		}
		obj, f, args := e.structOf(pos, ty)
		d, _ := e.c.env.Lookup(f.ConstName())
		ii, _ := d.Inductive()
		mk := kernel.Const(ii.Ctors[0], f.Levels()...)
		ct := instantiatePis(e.typeOfConst(mk), args[:ii.NumParams])
		var fs []*kernel.Expr
		for ct.Kind() == kernel.KPi {
			name := ct.Name()
			var v *kernel.Expr
			if slices.ContainsFunc(obj.parents, func(p parentInfo) bool { return p.Stored && p.Name == name }) {
				v = merge(pos, ct.Type())
			} else {
				v = addField(pos, name, ct.Type(), obj.Name)
			}
			fs = append(fs, v)
			ct = kernel.Instantiate(ct.Body(), v)
		}
		v := kernel.App(mk, append(slices.Clone(args[:ii.NumParams]), fs...)...)
		as := append([]ancestor{{ty, v}}, e.ancestors(pos, ty, v)...)
		avail = append(avail, as...)
		return v
	}
	for _, fd := range spec.Fields {
		switch fd := fd.(type) {
		case *syntax.NamedField:
			ty, _ := e.typ(fd.Type)
			for _, n := range fd.Names {
				addField(n.Pos(), n.Name, ty, t.obj.Name)
			}
		case *syntax.EmbeddedField:
			ty, _ := e.typ(fd.Type)
			ty = e.whnf(fd.Pos(), ty)
			obj, _, _ := e.structOf(fd.Pos(), ty)
			if obj == nil {
				if e.isMetaHead(fd.Pos(), ty) {
					panic(bailout{}) // reported
				}
				e.fail(fd.Pos(), "cannot embed %s: it is not a structure", e.str(ty))
			}
			probe := kernel.NewLocal(obj.Name, kernel.BDefault, ty)
			closure := append([]ancestor{{ty, probe}}, e.ancestors(fd.Pos(), ty, probe)...)
			overlap := slices.ContainsFunc(closure, func(a ancestor) bool { return find(fd.Pos(), a.typ) != nil })
			if !overlap {
				x := addField(fd.Pos(), obj.Name, ty, t.obj.Name)
				as := append([]ancestor{{ty, x}}, e.ancestors(fd.Pos(), ty, x)...)
				avail = append(avail, as...)
				promote(fd.Pos(), as)
				parents = append(parents, parentInfo{obj.Name, obj.KName, true})
				continue
			}
			v := merge(fd.Pos(), ty)
			promote(fd.Pos(), e.ancestors(fd.Pos(), ty, v))
			claim(fd.Pos(), obj.Name, t.obj.Name)
			parents = append(parents, parentInfo{obj.Name, obj.KName, false})
			virtuals = append(virtuals, virtualParent{obj.Name, ty, v})
		}
	}
	e.pop(pushed)
	// The promoted names stand for their values.
	// First the promoted names, whose values are over the fields, then
	// the fields themselves, which get those types.
	zeta := func(t *kernel.Expr) *kernel.Expr { return replace(e.instantiate(t), lets, vals) }
	fresh := make([]*kernel.Expr, len(own))
	for i, x := range own {
		fresh[i] = kernel.NewLocal(x.Name(), x.Info(), replace(zeta(x.Type()), own[:i], fresh[:i]))
	}
	for i, v := range virtuals {
		virtuals[i].term = replace(zeta(v.term), own, fresh)
		virtuals[i].typ = replace(zeta(v.typ), own, fresh)
	}
	return fresh, parents, virtuals
}
