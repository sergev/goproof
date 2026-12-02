package elab

import (
	"slices"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// The tactics that change the context of the main goal (§7.4): clear,
// rename, specialize, and generalize.

// lookupBinding returns the index of the visible binding named name in
// the scope of g, or -1.
func lookupBinding(g *goal, name string) int {
	for i := len(g.scope) - 1; i >= 0; i-- {
		if g.scope[i].name == name {
			return i
		}
	}
	return -1
}

// dependsOn reports whether the type or value of the local x mentions one
// of ids.
func (e *elab) dependsOn(x *kernel.Expr, ids map[uint64]bool) bool {
	if mentionsAny(e.instantiate(x.Type()), ids) {
		return true
	}
	return x.Value() != nil && mentionsAny(e.instantiate(x.Value()), ids)
}

// clearTactic removes locals from the context. The goal's metavariable
// keeps them in its context: they are only no longer visible.
func (e *elab) clearTactic(st *proofState, t *syntax.Clear) {
	g := st.goals[0]
	ids := map[uint64]bool{}
	for _, id := range t.Names {
		i := lookupBinding(g, id.Name)
		if i < 0 {
			e.tfail(st, id.Pos(), "clear: %s is not in the context", id.Name)
		}
		ids[g.scope[i].fvar.ID()] = true
	}
	var kept []binding
	for _, b := range g.scope {
		if ids[b.fvar.ID()] {
			continue
		}
		if e.dependsOn(b.fvar, ids) {
			e.tfail(st, t.Pos(), "clear: %s depends on %s", b.name, clearedNames(g, ids))
		}
		kept = append(kept, b)
	}
	if mentionsAny(e.target(g), ids) {
		e.tfail(st, t.Pos(), "clear: the target depends on %s", clearedNames(g, ids))
	}
	ng := e.newGoal(e.target(g), kept, t.Pos())
	e.assign(e.goalMeta(g), ng.mv)
	st.goals[0] = ng
}

// clearedNames lists the names of the locals ids of g, in order.
func clearedNames(g *goal, ids map[uint64]bool) string {
	var names []string
	for _, b := range g.scope {
		if ids[b.fvar.ID()] {
			names = append(names, b.name)
		}
	}
	return strings.Join(names, ", ")
}

// rename renames a local: it is reverted, with what depends on it, and
// introduced again under the new name, so that terms show it.
func (e *elab) rename(st *proofState, t *syntax.Rename) {
	g := st.goals[0]
	i := lookupBinding(g, t.Old.Name)
	if i < 0 {
		e.tfail(st, t.Old.Pos(), "rename: %s is not in the context", t.Old.Name)
	}
	if lookupBinding(g, t.New.Name) >= 0 {
		e.tfail(st, t.New.Pos(), "rename: %s is already in the context", t.New.Name)
	}
	x := g.scope[i].fvar
	reverted := e.revertLocals(st, map[uint64]bool{x.ID(): true}, t.Pos())
	for _, b := range reverted {
		name := b.name
		if b.fvar == x {
			name = t.New.Name
		}
		e.introOne(st, name, t.Pos())
	}
}

// specialize replaces a hypothesis h by an application of it.
func (e *elab) specialize(st *proofState, t *syntax.Specialize) {
	g := st.goals[0]
	head := t.App
	for {
		switch x := head.(type) {
		case *syntax.Call:
			head = x.Fun
			continue
		case *syntax.Bracket:
			head = x.X
			continue
		case *syntax.Paren:
			head = x.X
			continue
		}
		break
	}
	name, ok := head.(*syntax.Name)
	if !ok || head == t.App {
		e.tfail(st, t.App.Pos(), "specialize needs an application h(a, …) of a hypothesis h")
	}
	i := lookupBinding(g, name.Name)
	if i < 0 {
		e.tfail(st, name.Pos(), "specialize: %s is not in the context", name.Name)
	}
	var v, ty *kernel.Expr
	e.inGoal(g, func() {
		v, ty = e.elab(t.App, nil)
		e.resume(false)
	})
	e.replaceHyp(st, g.scope[i].fvar, name.Name, e.instantiate(ty), e.instantiate(v), t.Pos())
}

// generalize replaces a term of the target by a new local, and with as,
// adds the equation between them.
func (e *elab) generalize(st *proofState, t *syntax.Generalize) {
	g := st.goals[0]
	if lookupBinding(g, t.Var.Name) >= 0 {
		e.tfail(st, t.Var.Pos(), "generalize: %s is already in the context", t.Var.Name)
	}
	if t.Hyp != nil && (t.Hyp.Name == t.Var.Name || lookupBinding(g, t.Hyp.Name) >= 0) {
		e.tfail(st, t.Hyp.Pos(), "generalize: %s is already in the context", t.Hyp.Name)
	}
	var v, A *kernel.Expr
	e.inGoal(g, func() {
		v, A = e.elab(t.E, nil)
		e.resume(false)
	})
	v, A = e.instantiate(v), e.instantiate(A)
	target := e.target(g)
	x := kernel.NewLocal(t.Var.Name, kernel.BDefault, A)
	nt := replaceTerm(target, v, x)
	if kernel.Equal(nt, target) {
		e.tfail(st, t.E.Pos(), "generalize: %s does not occur in the target", e.str(v))
	}
	locals, args := []*kernel.Expr{x}, []*kernel.Expr{v}
	scope := append(slices.Clone(g.scope), binding{name: t.Var.Name, fvar: x})
	if t.Hyp != nil {
		h := kernel.NewLocal(t.Hyp.Name, kernel.BDefault, e.eq(t.Pos(), A, v, x))
		locals, args = append(locals, h), append(args, e.refl(t.Pos(), A, v))
		scope = append(scope, binding{name: t.Hyp.Name, fvar: h})
	}
	pi := e.piOver(locals, nt)
	if _, err := e.tc.Infer(pi); err != nil {
		e.c.stopIfInterrupted(err)
		e.tfail(st, t.Pos(), "generalize: the target with %s in place of %s is ill-typed", t.Var.Name, e.str(v))
	}
	ng := e.newGoal(nt, scope, t.Pos())
	m := e.addMeta(pi, ctxOf(g.scope), t.Pos(), "generalize", "a generalized goal")
	e.delay(e.metaOf(m), locals, ng.mv)
	e.assign(e.goalMeta(g), kernel.App(m, args...))
	st.goals[0] = ng
}

// refl returns Eq.Refl(a), where a has type A.
func (e *elab) refl(pos syntax.Pos, A, a *kernel.Expr) *kernel.Expr {
	return kernel.App(preludeConst("Eq.Refl", e.sortOfType(pos, A)), A, a)
}
