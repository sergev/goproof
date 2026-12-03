package elab

import (
	"goproof/kernel"
	"goproof/syntax"
)

// registerSimps adds the @simp theorems of a checked group to the
// package's simp set, if their statements are rules (§6.10).
func (c *checker) registerSimps(g *group) {
	for _, d := range g.decls {
		td, ok := d.decl.(*syntax.TheoremDecl)
		if !ok || !hasAttr(td, "simp") {
			continue
		}
		decl, ok := c.env.Lookup(d.obj.KName)
		if !ok || d.obj.state == stateFailed {
			continue
		}
		if lhs := simpLHS(decl.Type()); lhs.Kind() == kernel.KBVar {
			c.errorf(attrPos(td, "simp"), "@simp %s: its left side is a parameter, so it would rewrite every term", d.obj.Name)
			continue
		}
		c.pkg.Simps = append(c.pkg.Simps, d.obj.KName)
	}
}

// simpLHS returns the left side of a simp rule of type t, under its
// parameters: of a == b, of p <-> q, p of !p, or the proposition itself.
func simpLHS(t *kernel.Expr) *kernel.Expr {
	for t.Kind() == kernel.KPi {
		t = t.Body()
	}
	f, args := kernel.AppArgs(t)
	switch {
	case isPrelude(f, "Eq") && len(args) == 3:
		return args[1]
	case isPrelude(f, "Iff") && len(args) == 2:
		return args[0]
	case isPrelude(f, "Not") && len(args) == 1:
		return args[0]
	}
	return t
}

// attrPos returns the position of the attribute name of d.
func attrPos(d syntax.Decl, name string) syntax.Pos {
	for _, a := range d.Common().Attrs {
		if a.Name.Name == name {
			return a.Pos()
		}
	}
	return d.Pos()
}

// registerAutos adds the @auto theorems of a checked group, and the
// constructors of its @auto inductive types, to the package's hints.
func (c *checker) registerAutos(g *group) {
	for _, d := range g.decls {
		if !hasAttr(d.decl, "auto") || d.obj == nil || d.obj.state == stateFailed {
			continue
		}
		decl, ok := c.env.Lookup(d.obj.KName)
		if !ok {
			continue
		}
		if ii, ok := decl.Inductive(); ok {
			c.pkg.Autos = append(c.pkg.Autos, ii.Ctors...)
		} else {
			c.pkg.Autos = append(c.pkg.Autos, d.obj.KName)
		}
	}
}

// registerForwards adds the @forward theorems and axioms of a checked
// group to the package's rules, once their statements are checked to be
// rules (§6.10).
func (c *checker) registerForwards(g *group) {
	for _, d := range g.decls {
		if !hasAttr(d.decl, "forward") || d.obj == nil || d.obj.state == stateFailed {
			continue
		}
		decl, ok := c.env.Lookup(d.obj.KName)
		if !ok {
			continue
		}
		if msg := c.forwardRuleError(decl.Type()); msg != "" {
			c.errorf(attrPos(d.decl, "forward"), "@forward: %s", msg)
			continue
		}
		c.pkg.Forwards = append(c.pkg.Forwards, d.obj.KName)
	}
}

// forwardSet returns the rules of saturate that the package sees: its
// own, its imports' directly or not, and the prelude's.
func (c *checker) forwardSet() []kernel.Name {
	var out []kernel.Name
	for _, p := range c.instancePackages() {
		out = append(out, p.pkg.Forwards...)
	}
	return out
}

// autoSet returns the hints of auto that the package sees: its own, its
// imports' directly or not, and the prelude's.
func (c *checker) autoSet() []kernel.Name {
	var out []kernel.Name
	for _, p := range c.instancePackages() {
		out = append(out, p.pkg.Autos...)
	}
	return out
}

// simpSet returns the @simp theorems that the package sees: its own, its
// imports' directly or not, and the prelude's.
func (c *checker) simpSet() []kernel.Name {
	var out []kernel.Name
	for _, p := range c.instancePackages() {
		out = append(out, p.pkg.Simps...)
	}
	return out
}
