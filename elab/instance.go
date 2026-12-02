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
		v, _ := e.construct(d.Lbrace, t, d.Members)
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
			if c.instancesOverlap(a, b) {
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
	return e.unify(syntax.NoPos, ta, tb)
}

// instanceType returns the type of an instance, its parameters and levels
// as metavariables, or nil.
func (e *elab) instanceType(obj *Object) *kernel.Expr {
	d, ok := e.c.env.Lookup(obj.KName)
	if !ok {
		return nil
	}
	var ls []*kernel.Level
	for _, p := range d.LevelParams() {
		ls = append(ls, e.newLevelMeta(obj.Pos, p, "a level of "+obj.Name))
	}
	t := kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), ls)
	for t.Kind() == kernel.KPi {
		m := e.newMeta(t.Type(), obj.Pos, t.Name(), t.Name())
		t = kernel.Instantiate(t.Body(), m)
	}
	return t
}
