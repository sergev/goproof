package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// Instances (§6.8). An instance is a definition whose type is a class
// applied to arguments, registered for instance resolution.

// Instance is a declared instance of a package.
type Instance struct {
	Obj      *Object
	Class    kernel.Name
	Priority int
}

// defaultPriority is the priority of an instance without @priority.
const defaultPriority = 100

// priorityOf returns the priority that the attributes of d give.
func priorityOf(d syntax.Decl) int {
	for _, a := range d.Common().Attrs {
		if a.Name.Name == "priority" && len(a.Args) == 1 {
			if n, ok := a.Args[0].(*syntax.IntLit); ok && n.Value.IsInt64() {
				return int(n.Value.Int64())
			}
		}
	}
	return defaultPriority
}

// elabInstance elaborates an instance declaration.
func (c *checker) elabInstance(di *declInfo) bool {
	d := di.decl.(*syntax.InstanceDecl)
	own, implicit, ok := c.levelParams(d.Params)
	if !ok {
		return false
	}
	e, ok := c.declElab(di, own)
	return ok && e.protect(func() {
		e.pushVars()
		xs := e.signature(implicit, nil)
		t, _ := e.typ(d.Type)
		t = e.instantiate(t)
		class := e.classOf(t)
		if class == nil {
			if e.isMetaHead(d.Type.Pos(), t) {
				panic(bailout{}) // reported
			}
			e.fail(d.Type.Pos(), "%s is not an interface: an instance's type must be an interface applied to arguments", e.str(t))
		}
		var v *kernel.Expr
		if class.Kind == ObjInductive {
			// A class with several constructors: the value itself.
			if len(d.Members) != 1 || d.Members[0].Key != nil {
				e.fail(d.Lbrace, "an instance of %s gives its value as the one element of the literal", class.Name)
			}
			v = e.check(d.Members[0].Value, t)
		} else {
			v, _ = e.construct(d.Lbrace, t, d.Members)
		}
		e.pop(len(xs))
		ts := e.finish(e.piOver(xs, t), e.lamOver(xs, v))
		vs, lps := e.include(ts[0])
		lps = append(lps, own...)
		ts = e.finish(e.piOver(append(vs, xs...), t), e.lamOver(append(vs, xs...), v))
		e.bodyOnly(di.obj.Pos, ts[1], lps)
		e.closed(di.obj.Pos, ts...)
		e.add(di.obj.Pos, c.env.AddDefinition(di.obj.KName, lps, ts[0], ts[1]))
		c.pkg.Instances = append(c.pkg.Instances, &Instance{Obj: di.obj, Class: class.KName, Priority: priorityOf(d)})
	})
}

// checkOverlaps reports declared instances of the package that overlap:
// of one class and priority, with types that unify (§6.8). It reports the
// later one, in source order.
func (c *checker) checkOverlaps() {
	insts := slices.Clone(c.pkg.Instances)
	slices.SortFunc(insts, func(a, b *Instance) int { return int(a.Obj.Pos) - int(b.Obj.Pos) })
	for i, b := range insts {
		for _, a := range insts[:i] {
			if a.Class != b.Class || a.Priority != b.Priority {
				continue
			}
			if c.instancesOverlap(a, b) && !c.moreSpecific(a.Obj, b.Obj) && !c.moreSpecific(b.Obj, a.Obj) {
				c.errorf(b.Obj.Pos, "instance %s overlaps with %s: give one of them another @priority", b.Obj.Name, a.Obj.Name).
					Notef(a.Obj.Pos, "other instance %s", a.Obj.Name)
				break
			}
		}
	}
}

// instancesOverlap reports whether the types of two instances can match
// the same goal: they unify, with their parameters as metavariables.
func (c *checker) instancesOverlap(a, b *Instance) bool {
	e := c.newElab(nil)
	ta, tb := e.instanceType(a.Obj), e.instanceType(b.Obj)
	if ta == nil || tb == nil {
		return false
	}
	return e.keysMatch(ta, tb) && e.unify(syntax.NoPos, ta, tb)
}

// keysMatch reports whether two applications of a class may match: their
// arguments whose heads are constants have the same heads, class members
// read as their implementations. So Decidable[a < b] does not match
// Decidable[a <= b], although a < b unfolds to a + 1 <= b.
func (e *elab) keysMatch(a, b *kernel.Expr) bool {
	_, as := kernel.AppArgs(e.instantiate(a))
	_, bs := kernel.AppArgs(e.instantiate(b))
	if len(as) != len(bs) {
		return true
	}
	for i := range as {
		x, _ := kernel.AppArgs(as[i])
		y, _ := kernel.AppArgs(bs[i])
		x, y = e.memberHead(x, as[i]), e.memberHead(y, bs[i])
		if x.Kind() == kernel.KConst && y.Kind() == kernel.KConst && x.ConstName() != y.ConstName() {
			return false
		}
	}
	return true
}

// instanceType returns the type of an instance, its parameters and levels
// as metavariables, or nil.
func (e *elab) instanceType(obj *Object) *kernel.Expr {
	return e.instanceTypeOf(obj, true)
}

// instanceTypeOf returns the type of an instance, with its parameters as
// metavariables if flex, else as locals and its levels as parameters.
func (e *elab) instanceTypeOf(obj *Object, flex bool) *kernel.Expr {
	d, ok := e.c.env.Lookup(obj.KName)
	if !ok {
		return nil
	}
	t := d.Type()
	if flex {
		var ls []*kernel.Level
		for _, p := range d.LevelParams() {
			ls = append(ls, e.newLevelMeta(obj.Pos, p, "a level of "+obj.Name))
		}
		t = kernel.InstantiateLevelParams(t, d.LevelParams(), ls)
	}
	for t.Kind() == kernel.KPi {
		var m *kernel.Expr
		if flex {
			m = e.newMeta(t.Type(), obj.Pos, t.Name(), "the parameter "+t.Name()+" of "+obj.Name)
		} else {
			m = kernel.NewLocal(t.Name(), t.Info(), t.Type())
			e.push(t.Name(), m) // in the context of later metavariables
		}
		t = kernel.Instantiate(t.Body(), m)
	}
	return t
}

// moreSpecific reports whether the instance a is a strict special case
// of b (§6.8): b's type matches a's, but not the other way.
func (c *checker) moreSpecific(a, b *Object) bool {
	key := [2]*Object{a, b}
	if r, ok := c.specific[key]; ok {
		return r
	}
	matches := func(x, y *Object) bool {
		e := c.newElab(nil)
		tx, ty := e.instanceTypeOf(x, false), e.instanceTypeOf(y, true)
		return tx != nil && ty != nil && e.keysMatch(tx, ty) && e.unify(syntax.NoPos, ty, tx)
	}
	r := matches(a, b) && !matches(b, a)
	if c.specific == nil {
		c.specific = map[[2]*Object]bool{}
	}
	c.specific[key] = r
	return r
}
