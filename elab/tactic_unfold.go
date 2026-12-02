package elab

import (
	"strconv"

	"goproof/kernel"
	"goproof/syntax"
)

// unfold runs unfold (§7.4): each name in order, on the target or on the
// hypotheses after at.
func (e *elab) unfold(st *proofState, t *syntax.Unfold) {
	for _, p := range t.Names {
		obj := e.resolvePath(st, p)
		ok := e.atLocations(st, t.At, nil, func(id *syntax.Ident) {
			if id == nil {
				if !e.unfoldTarget(st, obj, p.Pos()) {
					e.tfail(st, p.Pos(), "unfold: %s does not occur in the target", pathString(p))
				}
			} else if !e.unfoldHyp(st, obj, id, p.Pos()) {
				e.tfail(st, p.Pos(), "unfold: %s does not occur in %s", pathString(p), id.Name)
			}
		})
		if !ok {
			e.tfail(st, p.Pos(), "unfold: %s does not occur anywhere", pathString(p))
		}
	}
}

// resolvePath returns the definition that a qualified name denotes.
func (e *elab) resolvePath(st *proofState, p *syntax.Path) *Object {
	obj := e.c.lookup(p.Parts[0].Name)
	for _, id := range p.Parts[1:] {
		if obj == nil {
			break
		}
		obj = e.c.method(obj, id.Name)
	}
	if obj == nil {
		e.tfail(st, p.Pos(), "undefined: %s", pathString(p))
	}
	e.recordObject(p.Parts[len(p.Parts)-1], obj)
	if obj.state == stateFailed {
		panic(bailout{})
	}
	if d, ok := e.c.env.Lookup(obj.KName); !ok || d.Value() == nil || obj.Kind != ObjFunc {
		e.tfail(st, p.Pos(), "unfold: %s is not a definition", pathString(p))
	}
	return obj
}

// occurs reports whether the constant of obj occurs in t.
func (e *elab) constOccurs(obj *Object, t *kernel.Expr) bool {
	found := false
	forEachExpr(t, func(x *kernel.Expr) bool {
		if x.Kind() == kernel.KConst && x.ConstName() == obj.KName {
			found = true
		}
		return !found
	})
	return found
}

// deltaBeta unfolds the constant of obj in t, and β-reduces where it was
// applied.
func (e *elab) deltaBeta(obj *Object, t *kernel.Expr) *kernel.Expr {
	d, _ := e.c.env.Lookup(obj.KName)
	var rec func(t *kernel.Expr) *kernel.Expr
	rec = func(t *kernel.Expr) *kernel.Expr {
		f, args := kernel.AppArgs(t)
		if f.Kind() == kernel.KConst && f.ConstName() == obj.KName {
			v := kernel.InstantiateLevelParams(d.Value(), d.LevelParams(), f.Levels())
			for i, a := range args {
				args[i] = rec(a)
			}
			return headBeta(v, args)
		}
		switch t.Kind() {
		case kernel.KApp:
			return kernel.App(rec(t.Fn()), rec(t.Arg()))
		case kernel.KLam:
			return kernel.Lam(t.Name(), t.Info(), rec(t.Type()), rec(t.Body()))
		case kernel.KPi:
			return kernel.Pi(t.Name(), t.Info(), rec(t.Type()), rec(t.Body()))
		case kernel.KLet:
			return kernel.Let(t.Name(), rec(t.Type()), rec(t.Value()), rec(t.Body()))
		case kernel.KProj:
			return kernel.Proj(t.ConstName(), t.Index(), rec(t.Arg()))
		}
		return t
	}
	return rec(t)
}

// equations returns the equations that unfold obj by one step: its leaf
// equations, or its unfolding equation if it has none. Nil if it is not
// recursive.
func (e *elab) unfoldEquations(obj *Object) []*Object {
	var out []*Object
	for i := 1; ; i++ {
		m := obj.Members["Eq"+itoa(i)]
		if m == nil {
			break
		}
		out = append(out, m)
	}
	if len(out) == 0 && obj.Members["Unfold"] != nil {
		out = append(out, obj.Members["Unfold"])
	}
	return out
}

func itoa(i int) string { return strconv.Itoa(i) }

// equationRule returns the rule of an equation theorem, with fresh
// metavariables for its parameters and levels.
func (e *elab) equationRule(st *proofState, eq *Object, pos syntax.Pos) eqRule {
	d, _ := e.c.env.Lookup(eq.KName)
	var ls []*kernel.Level
	for range d.LevelParams() {
		ls = append(ls, e.newLevelMeta(pos, "u", "a universe level of "+eq.Name))
	}
	h := kernel.Const(eq.KName, ls...)
	ty := kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), ls)
	return e.ruleOf(st, h, ty, false, pos)
}

// unfoldTarget unfolds obj in the target. It reports whether obj occurred.
func (e *elab) unfoldTarget(st *proofState, obj *Object, pos syntax.Pos) bool {
	if !e.constOccurs(obj, e.target(st.goals[0])) {
		return false
	}
	eqs := e.unfoldEquations(obj)
	if len(eqs) == 0 { // not recursive: only recursive functions have equations
		e.replaceGoal(st, e.deltaBeta(obj, e.target(st.goals[0])), pos)
		return true
	}
	for _, eq := range eqs {
		// The unfolding equation matches the calls it exposes: one step.
		n := 100
		if eq.Name == "Unfold" {
			n = 1
		}
		for range n {
			if !e.attempt(st, func() { e.rewriteTargetWith(st, e.equationRule(st, eq, pos), pos) }) {
				break
			}
		}
	}
	return true
}

// unfoldHyp unfolds obj in the hypothesis id.
func (e *elab) unfoldHyp(st *proofState, obj *Object, id *syntax.Ident, pos syntax.Pos) bool {
	g := st.goals[0]
	var hyp *kernel.Expr
	for j := len(g.scope) - 1; j >= 0; j-- {
		if g.scope[j].name == id.Name {
			hyp = g.scope[j].fvar
			break
		}
	}
	if hyp == nil {
		e.tfail(st, id.Pos(), "%s is not in the context", id.Name)
	}
	ty := e.instantiate(hyp.Type())
	if !e.constOccurs(obj, ty) {
		return false
	}
	eqs := e.unfoldEquations(obj)
	if len(eqs) == 0 { // not recursive: only recursive functions have equations
		e.replaceHyp(st, hyp, id.Name, e.deltaBeta(obj, ty), hyp, pos)
		return true
	}
	for _, eq := range eqs {
		n := 100
		if eq.Name == "Unfold" {
			n = 1
		}
		for range n {
			if !e.attempt(st, func() {
				e.rewriteHypWith(st, func() eqRule { return e.equationRule(st, eq, pos) }, id, pos)
			}) {
				break
			}
		}
	}
	return true
}

// replaceHyp replaces the hypothesis hyp, named name, by one of type ty
// with value val.
func (e *elab) replaceHyp(st *proofState, hyp *kernel.Expr, name string, ty, val *kernel.Expr, pos syntax.Pos) {
	k := -1
	for j, b := range st.goals[0].scope {
		if b.fvar == hyp {
			k = j
		}
	}
	e.have(st, name, ty, val, pos)
	ng := st.goals[0]
	ng.scope = append(ng.scope[:k:k], ng.scope[k+1:]...)
}
