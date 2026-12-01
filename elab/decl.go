package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// elabGroup elaborates a group of declarations and adds them to the
// environment. A recursive group here is a group of inductive types.
func (c *checker) elabGroup(g *group) {
	if g.recursive || isInductive(g.decls[0].obj) {
		c.elabInductives(g)
		return
	}
	d := g.decls[0]
	ok := false
	switch decl := d.decl.(type) {
	case *syntax.FuncDecl:
		ok = c.elabFunc(decl)
	case *syntax.TheoremDecl:
		ok = c.elabTheorem(decl)
	case *syntax.AxiomDecl:
		ok = c.elabAxiom(decl)
	case *syntax.TypeDecl:
		ok = c.elabAlias(decl)
	}
	if ok {
		d.obj.state = stateDone
	} else {
		d.obj.state = stateFailed
	}
}

func isInductive(obj *Object) bool {
	return obj.Kind == ObjInductive || obj.Kind == ObjStruct
}

// levelParams returns the level parameters declared in a bracket list,
// which come first (§5.2), and the other parameters.
func (c *checker) levelParams(ps []*syntax.ParamDecl) ([]string, []*syntax.ParamDecl, bool) {
	var names []string
	i := 0
	for ; i < len(ps) && ps[i].Level; i++ {
		for _, id := range ps[i].Names {
			if slices.Contains(names, id.Name) {
				c.errorf(id.Pos(), "duplicate level parameter %s", id.Name)
				return nil, nil, false
			}
			names = append(names, id.Name)
		}
	}
	return names, ps[i:], true
}

// signature elaborates bracket and ordinary parameters, and brings them
// into scope. It returns them as free variables.
func (e *elab) signature(implicit, explicit []*syntax.ParamDecl) []*kernel.Expr {
	xs := e.params(implicit, kernel.BImplicit, nil)
	return append(xs, e.params(explicit, kernel.BDefault, nil)...)
}

// add adds a declaration to the environment. The elaborator has checked
// it already, so a rejection is a bug.
func (e *elab) add(pos syntax.Pos, err error) {
	if err != nil {
		e.fail(pos, "internal error: the kernel rejected the declaration: %v", err)
	}
}

// isProp reports whether the type ty, the type of x, is a proposition.
func (e *elab) isProp(x syntax.Node, ty *kernel.Expr) bool {
	return kernel.LevelEquiv(e.sortOf(x, ty), kernel.LZero())
}

// elabFunc elaborates a function declaration into a definition (§6.5).
func (c *checker) elabFunc(d *syntax.FuncDecl) bool {
	lps, implicit, ok := c.levelParams(d.Sig.Implicit)
	if !ok {
		return false
	}
	e := c.newElab(lps)
	return e.protect(func() {
		xs := e.signature(implicit, d.Sig.Explicit)
		r, _ := e.typ(d.Result)
		if e.isProp(d.Result, r) {
			e.fail(d.Name.Pos(), "the result type of %s is a proposition: use theorem, not func", d.Name.Name)
		}
		body := e.block(d.Body, r)
		e.pop(len(xs))
		obj := c.pkg.Scope[d.Name.Name]
		e.add(d.Name.Pos(), c.env.AddDefinition(obj.KName, lps, kernel.PiOver(xs, r), kernel.LamOver(xs, body)))
	})
}

// elabTheorem elaborates a theorem (§6.6). Until M7, its proof is a lone
// exact or sorry.
func (c *checker) elabTheorem(d *syntax.TheoremDecl) bool {
	lps, implicit, ok := c.levelParams(d.Sig.Implicit)
	if !ok {
		return false
	}
	e := c.newElab(lps)
	return e.protect(func() {
		xs := e.signature(implicit, d.Sig.Explicit)
		stmt, _ := e.typ(d.Statement)
		if !e.isProp(d.Statement, stmt) {
			e.fail(d.Name.Pos(), "the statement of %s is not a proposition", d.Name.Name)
		}
		proof := e.proof(d.Body, stmt)
		e.pop(len(xs))
		obj := c.pkg.Scope[d.Name.Name]
		e.add(d.Name.Pos(), c.env.AddTheorem(obj.KName, lps, kernel.PiOver(xs, stmt), kernel.LamOver(xs, proof)))
	})
}

// proof elaborates a tactic block that proves goal. Until M7, the block
// must be a lone exact or sorry.
func (e *elab) proof(b *syntax.TacticBlock, goal *kernel.Expr) *kernel.Expr {
	if len(b.Tactics) == 1 {
		switch t := b.Tactics[0].(type) {
		case *syntax.Exact:
			return e.check(t.E, goal)
		case *syntax.SorryTactic:
			p, _ := e.sorry(&syntax.Sorry{Span: t.Span}, goal)
			return p
		}
	}
	pos := b.Pos()
	if len(b.Tactics) > 0 {
		pos = b.Tactics[0].Pos()
	}
	e.c.unsupported(pos, "tactics other than a lone exact or sorry are", "M7")
	panic(bailout{})
}

// elabAxiom elaborates an axiom.
func (c *checker) elabAxiom(d *syntax.AxiomDecl) bool {
	lps, implicit, ok := c.levelParams(d.Sig.Implicit)
	if !ok {
		return false
	}
	e := c.newElab(lps)
	return e.protect(func() {
		xs := e.signature(implicit, d.Sig.Explicit)
		t, _ := e.typ(d.Type)
		e.pop(len(xs))
		obj := c.pkg.Scope[d.Name.Name]
		e.add(d.Name.Pos(), c.env.AddAxiom(obj.KName, lps, kernel.PiOver(xs, t)))
	})
}

// elabAlias elaborates a type alias into a definition, which the
// elaborator unfolds where it is used (§6.7.1).
func (c *checker) elabAlias(d *syntax.TypeDecl) bool {
	lps, params, ok := c.levelParams(d.Params)
	if !ok {
		return false
	}
	e := c.newElab(lps)
	return e.protect(func() {
		xs := e.signature(params, nil)
		t, l := e.typ(d.Spec.(*syntax.Alias).Type)
		e.pop(len(xs))
		ty := kernel.PiOver(xs, kernel.Sort(l))
		obj := c.pkg.Scope[d.Name.Name]
		e.add(d.Name.Pos(), c.env.AddDefinition(obj.KName, lps, ty, kernel.LamOver(xs, t)))
	})
}

// elabInductives elaborates a group of inductive types (T7).
func (c *checker) elabInductives(g *group) {
	for _, d := range g.decls {
		d.obj.state = stateFailed
	}
}
