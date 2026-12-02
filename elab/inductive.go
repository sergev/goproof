package elab

import (
	"errors"
	"slices"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// indType is a type of an inductive group being elaborated.
type indType struct {
	file     *syntax.SourceFile
	fields   []*kernel.Expr // a structure's fields, with embedding
	virtuals []virtualParent
	decl     *syntax.TypeDecl
	obj      *Object
	indices  []*kernel.Expr
	fvar     *kernel.Expr // stands for the type in its constructors
	ctors    []kernel.Ctor
}

// elabInductives elaborates a group of inductive types and structures,
// and adds it to the environment (§6.7.2, §6.7.3).
func (c *checker) elabInductives(g *group) {
	types := make([]*indType, len(g.decls))
	for i, d := range g.decls {
		td := d.decl.(*syntax.TypeDecl)
		if spec, ok := td.Spec.(*syntax.Interface); ok {
			// An interface is elaborated as the structure it stands for.
			td = &syntax.TypeDecl{DeclCommon: td.DeclCommon, Name: td.Name, Params: td.Params, Spec: interfaceStruct(spec)}
		}
		types[i] = &indType{file: d.file, decl: td, obj: d.obj}
	}
	first := types[0].decl
	lps, _, ok := c.levelParams(first.Params)
	for _, t := range types[1:] {
		other, _, ok2 := c.levelParams(t.decl.Params)
		ok = ok && ok2
		if ok && !slices.Equal(lps, other) {
			c.errorf(first.Name.Pos(), "types of a mutual group must have the same parameters: %s", typeNames(types))
			ok = false
		}
	}
	// The variables of all the types, which become their first
	// parameters.
	var vs, fileVars []*variable
	for _, d := range g.decls {
		for _, v := range varsOf(d) {
			if !slices.Contains(vs, v) {
				vs = append(vs, v)
			}
		}
		fileVars = append(fileVars, d.vars...)
	}
	var e *elab
	if ok {
		e, ok = c.varElab(vs, fileVars, lps, first.Name.Pos())
	}
	var auxs []*auxType
	ok = ok && e.protect(func() { auxs = e.inductives(types, e.lparams) })
	var objs []*Object
	for _, t := range types {
		if ok {
			t.obj.state = stateDone
		} else {
			t.obj.state = stateFailed
		}
		objs = append(objs, t.obj)
	}
	if ok {
		objs = append(objs, c.declareAux(types[0].obj, auxs)...)
		c.deriveGroup(objs)
		c.conversions(auxs)
		for _, d := range g.decls {
			c.derive(d)
		}
		for _, t := range types {
			c.deriveDecEq(t.obj)
		}
	}
}

func typeNames(types []*indType) string {
	var names []string
	for _, t := range types {
		names = append(names, t.obj.Name)
	}
	return strings.Join(names, ", ")
}

func (e *elab) inductives(types []*indType, lps []string) []*auxType {
	c := e.c
	// The parameters are those of the first type; the others must have
	// the same ones.
	e.pushVars()
	vars := slices.Clone(e.varLocals)
	_, ps0, _ := c.levelParams(types[0].decl.Params)
	params := e.signature(ps0, nil)
	paramNames := make([][]string, len(types))
	paramNames[0] = scopeNames(e.scope[len(e.scope)-len(params):])
	e.pop(len(params))
	for k, t := range types[1:] {
		_, ps, _ := c.levelParams(t.decl.Params)
		xs := e.signature(ps, nil)
		paramNames[k+1] = scopeNames(e.scope[len(e.scope)-len(xs):])
		e.pop(len(xs))
		sort := kernel.Sort(kernel.LZero())
		if len(xs) != len(params) || !e.isDefEq(t.decl.Pos(), e.piOver(xs, sort), e.piOver(params, sort)) {
			e.fail(types[0].decl.Name.Pos(), "types of a mutual group must have the same parameters: %s", typeNames(types))
		}
	}
	// Variables come first (§6.4).
	params = append(vars, params...)
	for k := range paramNames {
		var names []string
		for _, x := range vars {
			names = append(names, x.Name())
		}
		paramNames[k] = append(names, paramNames[k]...)
	}
	pushParams := func(k int) {
		for i, x := range params {
			e.push(paramNames[k][i], x)
		}
	}

	// Headers: indices and universes.
	var level *kernel.Level
	given := 0
	for k, t := range types {
		c.file = t.file
		pushParams(k)
		var indices []*syntax.ParamDecl
		var universe syntax.Expr
		switch spec := t.decl.Spec.(type) {
		case *syntax.Inductive:
			indices, universe = spec.Indices, spec.Universe
		case *syntax.Struct:
			universe = spec.Universe
		}
		t.indices = e.params(indices, kernel.BDefault, nil)
		e.finish(e.piOver(append(slices.Clone(params), t.indices...), propType))
		e.pop(len(t.indices) + len(params))
		if universe == nil {
			continue
		}
		given++
		u, _ := e.elab(universe, nil)
		u = e.whnf(universe.Pos(), u)
		if u.Kind() != kernel.KSort {
			e.fail(universe.Pos(), "the universe of %s must be Prop, Type, or Sort", t.obj.Name)
		}
		if level != nil && !kernel.LevelEquiv(level, u.SortLevel()) {
			e.fail(types[0].decl.Name.Pos(), "types of a mutual group must be in the same universe: %s", typeNames(types))
		}
		level = u.SortLevel()
	}
	if given != 0 && given != len(types) {
		e.fail(types[0].decl.Name.Pos(), "types of a mutual group must be in the same universe: %s", typeNames(types))
	}
	// A universe that is not given is Sort(?result + 1) while the
	// constructors are elaborated, so that it matches Type(u).
	sortLevel := level
	var result *lmeta
	if sortLevel == nil {
		r := e.newLevelMeta(types[0].decl.Name.Pos(), "result", "the universe of "+types[0].obj.Name)
		result = e.levelMetaOf(r)
		sortLevel = kernel.LSucc(r)
	}

	// The types stand for themselves as free variables in their
	// constructors.
	if c.groupLocals == nil {
		c.groupLocals = map[*Object]*kernel.Expr{}
	}
	defer func() {
		for _, t := range types {
			delete(c.groupLocals, t.obj)
		}
	}()
	for _, t := range types {
		t.fvar = kernel.NewLocal(t.obj.Name, kernel.BDefault, e.piOver(params, e.piOver(t.indices, kernel.Sort(sortLevel))))
		c.groupLocals[t.obj] = t.fvar
	}

	// Constructors.
	var fieldLevels []*kernel.Level
	pos := map[kernel.Name]syntax.Pos{}
	for k, t := range types {
		pos[t.obj.KName] = t.decl.Name.Pos()
		pushParams(k)
		for i, x := range t.indices {
			e.push(indexName(t.decl, i), x)
		}
		switch spec := t.decl.Spec.(type) {
		case *syntax.Inductive:
			for _, ct := range spec.Ctors {
				ty, ls := e.ctor(t, params, ct.Implicit, ct.Fields, ct.Result, ct.Name)
				name := t.obj.Members[ct.Name.Name].KName
				t.ctors = append(t.ctors, kernel.Ctor{Name: name, Type: ty})
				pos[name] = ct.Name.Pos()
				fieldLevels = append(fieldLevels, ls...)
			}
		case *syntax.Struct:
			var ty *kernel.Expr
			var ls []*kernel.Level
			if slices.ContainsFunc(spec.Fields, func(f syntax.Field) bool { _, ok := f.(*syntax.EmbeddedField); return ok }) {
				own, parents, virtuals := e.structFields(t, spec)
				t.fields, t.virtuals, t.obj.parents = own, virtuals, parents
				for _, x := range own {
					ls = append(ls, e.sortOf(t.decl.Name, x.Type()))
				}
				ty = e.piOver(params, e.piOver(own, kernel.App(t.fvar, params...)))
			} else {
				var fields []*syntax.ParamDecl
				for _, f := range spec.Fields {
					f := f.(*syntax.NamedField)
					fields = append(fields, &syntax.ParamDecl{Names: f.Names, Type: f.Type})
				}
				ty, ls = e.ctor(t, params, nil, fields, nil, t.decl.Name)
			}
			name := t.obj.Members["Mk"].KName
			t.ctors = append(t.ctors, kernel.Ctor{Name: name, Type: ty})
			pos[name] = t.decl.Name.Pos()
			fieldLevels = append(fieldLevels, ls...)
		}
		e.pop(len(t.indices) + len(params))
	}

	e.resume(true)
	e.solvePostponed()
	n := e.checkNested(types, params, pos)

	// The smallest universe, at least Type, that holds the fields. The
	// group's own types count as Type here.
	var subst []*kernel.Level // for ?result
	if level == nil {
		level = kernel.LNum(1)
		zero := []*kernel.Level{kernel.LZero()}
		for _, l := range fieldLevels {
			level = kernel.LMax(level, kernel.InstantiateLevel(l, []string{result.name}, zero))
		}
		level = factorSucc(kernel.NormalizeLevel(level))
		if result.val != nil {
			if fixed := kernel.LSucc(e.instLevel(result.val)); kernel.LevelGeq(fixed, level) {
				level = fixed
			} else {
				e.fail(types[0].decl.Name.Pos(), "%s must be in %s, but its fields need %s",
					types[0].obj.Name, e.str(kernel.Sort(fixed)), e.str(kernel.Sort(level)))
			}
		}
		if r, n := level.Offset(); n > 0 {
			subst = []*kernel.Level{succN(r, n-1)}
		}
	}

	// Structures and interfaces are not recursive (§6.7.3): their fields
	// are projections.
	for _, t := range types {
		if _, ok := t.decl.Spec.(*syntax.Struct); !ok {
			continue
		}
		for _, ct := range t.ctors {
			for f := ct.Type; f.Kind() == kernel.KPi; f = f.Body() {
				for _, u := range types {
					if occurs(u.fvar, f.Type()) {
						e.fail(t.decl.Name.Pos(), "%s cannot contain %s: a structure or interface is not recursive; use an inductive type", t.obj.Name, u.obj.Name)
					}
				}
			}
		}
	}

	// Replace the free variables by the constants.
	ls := make([]*kernel.Level, len(lps))
	for i, p := range lps {
		ls[i] = kernel.LParam(p)
	}
	var auxs []*auxType
	if len(n.occs) > 0 {
		auxs = n.translate(types, params, level, types[0].decl.Name.Pos())
	}
	fvars := make([]*kernel.Expr, len(types))
	consts := make([]*kernel.Expr, len(types))
	for k, t := range types {
		fvars[k], consts[k] = t.fvar, kernel.Const(t.obj.KName, ls...)
	}
	for _, a := range auxs {
		fvars, consts = append(fvars, a.fvar), append(consts, kernel.Const(a.kname, ls...))
	}
	ind := make([]kernel.IndType, len(types)+len(auxs))
	for k := range ind {
		var ctors []kernel.Ctor
		if k < len(types) {
			t := types[k]
			ind[k] = kernel.IndType{
				Name: t.obj.KName,
				Type: e.piOver(params, e.piOver(t.indices, kernel.Sort(level))),
			}
			ctors = t.ctors
		} else {
			a := auxs[k-len(types)]
			ind[k] = kernel.IndType{Name: a.kname, Type: a.typ}
			ctors = a.ctors
		}
		t := types[min(k, len(types)-1)]
		for _, ct := range ctors {
			ct.Type = kernel.Instantiate(kernel.Abstract(ct.Type, fvars...), consts...)
			if result != nil {
				if subst == nil && mentionsLevel(ct.Type, result.name) {
					e.fail(t.decl.Name.Pos(), "cannot determine the universe of %s: give it", t.obj.Name)
				}
				ct.Type = kernel.InstantiateLevelParams(ct.Type, []string{result.name}, subst)
			}
			ct.Type = e.finish(ct.Type)[0]
			ind[k].Ctors = append(ind[k].Ctors, ct)
		}
	}
	for _, t := range ind {
		e.closed(types[0].decl.Name.Pos(), t.Type)
		for _, ct := range t.Ctors {
			e.closed(types[0].decl.Name.Pos(), ct.Type)
		}
	}
	if err := c.env.AddInductive(lps, len(params), ind); err != nil {
		var ke *kernel.Error
		p := types[0].decl.Name.Pos()
		msg := err.Error()
		if errors.As(err, &ke) {
			msg = ke.Msg
			if q, ok := pos[ke.Decl]; ok {
				p = q
			}
		}
		e.fail(p, "%s", msg)
	}
	// The virtual parents of structures (§6.7.3): S.P rebuilds P from the
	// fields of a value of S.
	for _, t := range types {
		for _, vp := range t.virtuals {
			sty := kernel.App(t.fvar, params...)
			x := kernel.NewLocal("x", kernel.BDefault, sty)
			var projs []*kernel.Expr
			for i := range t.fields {
				projs = append(projs, kernel.Proj(t.obj.KName, i, x))
			}
			val := replace(vp.term, t.fields, projs)
			bs := append(slices.Clone(params), x)
			dty := kernel.Instantiate(kernel.Abstract(e.piOver(bs, vp.typ), fvars...), consts...)
			dval := kernel.Instantiate(kernel.Abstract(e.lamOver(bs, val), fvars...), consts...)
			if result != nil {
				dty = kernel.InstantiateLevelParams(dty, []string{result.name}, subst)
				dval = kernel.InstantiateLevelParams(dval, []string{result.name}, subst)
			}
			ts := e.finish(dty, dval)
			e.closed(t.decl.Name.Pos(), ts...)
			name := t.obj.KName.Append(vp.name)
			e.add(t.decl.Name.Pos(), c.env.AddDefinition(name, lps, ts[0], ts[1]))
			if t.obj.Members == nil {
				t.obj.Members = map[string]*Object{}
			}
			t.obj.Members[vp.name] = &Object{Kind: ObjFunc, Name: vp.name, KName: name, Pos: t.decl.Name.Pos(), Parent: t.obj, state: stateDone}
		}
		if t.fields != nil {
			// The fields, as the constructor has them after merging.
			for n, m := range t.obj.Members {
				if m.Kind == ObjField {
					delete(t.obj.Members, n)
				}
			}
			d, _ := c.env.Lookup(t.obj.KName)
			ii, _ := d.Inductive()
			declareFields(c.env, t.obj, ii)
		}
	}
	for _, t := range types {
		if t.obj.class {
			e.addClassMembers(t, lps, params)
		}
	}
	for _, a := range auxs {
		t := kernel.LamOver(params, kernel.Instantiate(kernel.Abstract(a.occ.term(), fvars...), consts...))
		if result != nil {
			t = kernel.InstantiateLevelParams(t, []string{result.name}, subst)
		}
		a.occTerm = e.finish(t)[0]
	}
	return auxs
}

// factorSucc rewrites max(a + 1, b + 1) as max(a, b) + 1, so that
// universes read as Type(max(u, v)).
func factorSucc(l *kernel.Level) *kernel.Level {
	if l.Kind() != kernel.LevelMax {
		return l
	}
	a, b := l.Args()
	a, b = factorSucc(a), factorSucc(b)
	if a.Kind() == kernel.LevelSucc && b.Kind() == kernel.LevelSucc {
		pa, _ := a.Args()
		pb, _ := b.Args()
		return kernel.LSucc(factorSucc(kernel.LMax(pa, pb)))
	}
	return kernel.LMax(a, b)
}

// mentionsLevel reports whether t mentions the level parameter p.
func mentionsLevel(t *kernel.Expr, p string) bool {
	found := false
	forEachLevel(t, func(l *kernel.Level) {
		found = found || slices.Contains(levelParamsOf(l, nil), p)
	})
	return found
}

func scopeNames(bs []binding) []string {
	out := make([]string, len(bs))
	for i, b := range bs {
		out[i] = b.name
	}
	return out
}

// indexName returns the name of index i of a type declaration.
func indexName(d *syntax.TypeDecl, i int) string {
	spec, ok := d.Spec.(*syntax.Inductive)
	if !ok {
		return "_"
	}
	for _, p := range spec.Indices {
		if len(p.Names) == 0 {
			if i == 0 {
				return "_"
			}
			i--
			continue
		}
		if i < len(p.Names) {
			return p.Names[i].Name
		}
		i -= len(p.Names)
	}
	return "_"
}

// ctor elaborates a constructor of type t. Index names it mentions become
// its implicit parameters (§6.7.2). It returns the constructor's type,
// with the group's free variables, and the universe levels of its fields.
func (e *elab) ctor(t *indType, params []*kernel.Expr, implicit, fields []*syntax.ParamDecl, result syntax.Expr, name *syntax.Ident) (*kernel.Expr, []*kernel.Level) {
	own := e.params(implicit, kernel.BImplicit, nil)
	own = append(own, e.params(fields, kernel.BDefault, nil)...)
	var r *kernel.Expr
	if result != nil {
		r, _ = e.typ(result)
	} else if len(t.indices) > 0 {
		e.fail(name.Pos(), "constructor %s needs a result type: %s has indices", name.Name, t.obj.Name)
	} else {
		r = kernel.App(t.fvar, params...)
	}
	var levels []*kernel.Level
	for _, x := range own {
		levels = append(levels, e.sortOf(name, x.Type()))
	}
	e.pop(len(own))
	body := e.piOver(own, r)
	// The indices it mentions, directly or through other indices.
	used := make([]bool, len(t.indices))
	for i := len(t.indices) - 1; i >= 0; i-- {
		x := t.indices[i]
		used[i] = occurs(x, body)
		for j := i + 1; j < len(t.indices) && !used[i]; j++ {
			used[i] = used[j] && occurs(x, t.indices[j].Type())
		}
	}
	var idx []*kernel.Expr
	for i, x := range t.indices {
		if !used[i] {
			continue
		}
		ty := x.Type()
		for j, y := range idx {
			ty = kernel.Instantiate(kernel.Abstract(ty, t.indices[indexOf(used, j)]), y)
		}
		y := kernel.NewLocal(x.Name(), kernel.BImplicit, ty)
		body = kernel.Instantiate(kernel.Abstract(body, x), y)
		idx = append(idx, y)
		levels = append(levels, e.sortOf(name, ty))
	}
	return e.piOver(params, e.piOver(idx, body)), levels
}

// indexOf returns the position of the j-th used index.
func indexOf(used []bool, j int) int {
	for i, u := range used {
		if u {
			if j == 0 {
				return i
			}
			j--
		}
	}
	return -1
}

// occurs reports whether the free variable x occurs in t.
func occurs(x, t *kernel.Expr) bool {
	return t.HasFVar() && kernel.Abstract(t, x) != t
}
