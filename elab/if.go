package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// ifExpr elaborates if c { t } else { e } as Ite(c, inst, t, e), and
// if h := c { t } else { e } as Dite(c, inst, λh. t, λh. e), where inst
// decides c (§5.11, §8.5).
func (e *elab) ifExpr(x *syntax.If, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e.requirePrelude(x.Pos(), "Dite")
	c := e.prop(x.Cond)
	inst := e.decision(x.Cond.Pos(), c)
	A := expected
	if A == nil || e.isMetaHead(x.Pos(), A) {
		A = e.freshType(x.Pos(), "the type of if")
	}
	branch := func(h *kernel.Expr, body func() *kernel.Expr) *kernel.Expr {
		if h == nil {
			return body()
		}
		e.push(h.Name(), h)
		t := body()
		e.pop(1)
		return e.lamOver([]*kernel.Expr{h}, t)
	}
	var hThen, hElse *kernel.Expr
	if x.Name != nil {
		hThen = kernel.NewLocal(x.Name.Name, kernel.BDefault, c)
		hElse = kernel.NewLocal(x.Name.Name, kernel.BDefault, kernel.App(preludeConst("Not"), c))
	}
	t := branch(hThen, func() *kernel.Expr { return e.block(x.Then, A) })
	f := branch(hElse, func() *kernel.Expr {
		switch el := x.Else.(type) {
		case *syntax.ElseIf:
			v, ty := e.ifExpr(el.If, e.instantiate(A))
			e.ensure(el.If, ty, A)
			return v
		case *syntax.ElseBlock:
			return e.block(el.Block, e.instantiate(A))
		}
		panic("unknown else")
	})
	A = e.instantiate(A)
	name := "Ite"
	if x.Name != nil {
		name = "Dite"
	}
	l := e.sortOfType(x.Pos(), A)
	return e.instantiate(kernel.App(preludeConst(name, l), A, c, inst, t, f)), A
}

// decision returns an instance of Decidable[c], resolved now or pending.
func (e *elab) decision(pos syntax.Pos, c *kernel.Expr) *kernel.Expr {
	e.requirePrelude(pos, "Decidable")
	m := e.newMeta(kernel.App(preludeConst("Decidable"), c), pos, "inst", "the decision of the condition")
	e.instProblems = append(e.instProblems, instProblem{m, pos, slices.Clone(e.scope)})
	e.synthInstances(false)
	return m
}

// isDecide reports whether x is decide(p), with decide the prelude's.
func (e *elab) isDecide(x *syntax.Call) bool {
	n, ok := x.Fun.(*syntax.Name)
	if !ok || n.Name != "decide" || len(x.Args) != 1 || e.local(n.Name) != nil {
		return false
	}
	obj := e.c.lookup(n.Name)
	return obj != nil && obj.KName == kernel.MkName(preludePath, "decide")
}

// decide elaborates decide(p) as decide[p](inst), with inst a decision of
// the proposition p (§5.7). Given a decision instead, it is applied as is.
func (e *elab) decide(x *syntax.Call) (*kernel.Expr, *kernel.Expr) {
	a := x.Args[0]
	t, ty := e.elab(a, nil)
	t, ty = e.instantiate(t), e.instantiate(ty)
	var p, inst *kernel.Expr
	switch w := e.whnf(a.Pos(), ty); {
	case w.Kind() == kernel.KSort && e.isDefEq(a.Pos(), w, propType):
		p = t
		inst = e.decision(a.Pos(), p)
	case e.isDefEq(a.Pos(), w, boolType):
		p = e.eq(a.Pos(), boolType, t, preludeConst("Bool.true"))
		inst = e.decision(a.Pos(), p)
	default:
		f, args := kernel.AppArgs(w)
		if shortName(f) != "Decidable" || len(args) != 1 {
			d := e.c.errorf(a.Pos(), "decide takes a proposition")
			d.Notef(a.Pos(), "found %s", e.str(ty))
			e.failDiag(d)
		}
		p, inst = args[0], t
	}
	return kernel.App(preludeConst("decide"), p, inst), boolType
}
