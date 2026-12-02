package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// Package-level variables (§6.4). A declaration elaborates with the
// variables it mentions in scope, as locals and level parameters, and
// takes as parameters those its signature needs.

// varsOf returns the variables that d mentions, directly or through the
// types of other variables, in order of declaration.
func varsOf(d *declInfo) []*variable {
	need := map[*variable]bool{}
	var visit func(refs []*Object)
	visit = func(refs []*Object) {
		for _, r := range refs {
			if r.Kind == ObjVar && !need[r.Var] {
				need[r.Var] = true
				visit(r.Var.info.refs)
			}
		}
	}
	visit(d.refs)
	var out []*variable
	for _, v := range d.vars {
		if need[v] {
			out = append(out, v)
		}
	}
	return out
}

// declElab returns an elaborator for d, whose own level parameters are
// own. The level variables it mentions come first.
func (c *checker) declElab(d *declInfo, own []string) (*elab, bool) {
	return c.varElab(varsOf(d), d.vars, own, d.obj.Pos)
}

// varElab returns an elaborator with the variables vs, of the file
// variables fileVars, and the level parameters own.
func (c *checker) varElab(vs, fileVars []*variable, own []string, pos syntax.Pos) (*elab, bool) {
	var lps []string
	for _, v := range vs {
		if v.level {
			if slices.Contains(own, v.id.Name) {
				c.errorf(pos, "level parameter %s shadows variable %s", v.id.Name, v.id.Name)
				return nil, false
			}
			lps = append(lps, v.id.Name)
		}
	}
	e := c.newElab(append(lps, own...))
	e.vars, e.fileVars = vs, fileVars
	return e, true
}

// pushVars brings the term variables into scope.
func (e *elab) pushVars() {
	for _, v := range e.vars {
		if v.level {
			continue
		}
		ty, _ := e.typ(v.typ)
		var xs []*kernel.Expr
		if v.bi == kernel.BImplicit {
			xs = e.instanceParams(v.id.Name, ty, v.typ)
			if len(xs) == 1 {
				xs[0] = kernel.NewLocal(xs[0].Name(), xs[0].Info(), e.finish(xs[0].Type())[0])
			}
		} else {
			xs = []*kernel.Expr{kernel.NewLocal(v.id.Name, v.bi, e.finish(ty)[0])}
		}
		for _, x := range xs {
			e.scope = append(e.scope, binding{name: x.Name(), fvar: x, v: v})
			e.varLocals = append(e.varLocals, x)
		}
	}
}

// include returns the variables that a declaration takes as parameters:
// those that occur in its signature sig, and those in their types. It
// returns the term variables as locals, and the level variables.
func (e *elab) include(sig *kernel.Expr) ([]*kernel.Expr, []string) {
	sig = e.instantiate(sig)
	need := map[uint64]bool{}
	levels := map[string]bool{}
	mark := func(t *kernel.Expr) {
		forEachExpr(t, func(x *kernel.Expr) bool {
			if x.Kind() == kernel.KFVar {
				need[x.ID()] = true
			}
			return x.HasFVar()
		})
		forEachLevel(t, func(l *kernel.Level) {
			for _, p := range levelParamsOf(l, nil) {
				levels[p] = true
			}
		})
	}
	mark(sig)
	for i := len(e.varLocals) - 1; i >= 0; i-- {
		if x := e.varLocals[i]; need[x.ID()] {
			mark(x.Type())
		}
	}
	// An instance variable comes with the variables of its type.
	for _, x := range e.varLocals {
		if x.Info() == kernel.BInstImplicit && !need[x.ID()] && !mentionsOutside(x.Type(), need, e.varLocals) {
			need[x.ID()] = true
		}
	}
	var xs []*kernel.Expr
	for _, x := range e.varLocals {
		if need[x.ID()] {
			xs = append(xs, x)
		}
	}
	var lps []string
	for _, v := range e.vars {
		if v.level && levels[v.id.Name] {
			lps = append(lps, v.id.Name)
		}
	}
	return xs, lps
}

// bodyOnly reports a variable that the value of a declaration uses, but
// its signature does not: lps are the level parameters of the
// declaration.
func (e *elab) bodyOnly(pos syntax.Pos, val *kernel.Expr, lps []string) {
	for _, x := range e.varLocals {
		if occurs(x, val) {
			p := pos
			if q, ok := e.varUse[x.ID()]; ok {
				p = q
			}
			e.fail(p, "variable %s is used only in the body: mention it in the signature", x.Name())
		}
	}
	for _, v := range e.vars {
		if v.level && !slices.Contains(lps, v.id.Name) && mentionsLevel(val, v.id.Name) {
			e.fail(pos, "variable %s is used only in the body: mention it in the signature", v.id.Name)
		}
	}
}

// noShadow reports a parameter of a declaration named like a variable.
func (e *elab) noShadow(ps []*syntax.ParamDecl) {
	for _, p := range ps {
		for _, id := range p.Names {
			for _, v := range e.fileVars {
				if v.id.Name == id.Name {
					e.fail(id.Pos(), "parameter %s shadows variable %s", id.Name, v.id.Name)
				}
			}
		}
	}
}

// elabVar checks the type of a variable.
func (c *checker) elabVar(d *declInfo) bool {
	v := d.obj.Var
	if v.level {
		return true
	}
	e, ok := c.declElab(d, nil)
	if !ok {
		return false
	}
	return e.protect(func() {
		e.pushVars()
		ty, _ := e.typ(v.typ)
		if v.bi == kernel.BImplicit {
			e.instanceParams(v.id.Name, ty, v.typ) // the shorthand settles ty
		}
		e.finish(ty)
	})
}

// noDuplicates reports a parameter name declared twice.
func (e *elab) noDuplicates(lists ...[]*syntax.ParamDecl) {
	seen := map[string]bool{}
	for _, ps := range lists {
		for _, p := range ps {
			for _, id := range p.Names {
				if id.Name == "_" {
					continue
				}
				if seen[id.Name] {
					e.fail(id.Pos(), "duplicate parameter %s", id.Name)
				}
				seen[id.Name] = true
			}
		}
	}
}
