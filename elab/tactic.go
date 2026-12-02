package elab

import (
	"fmt"
	"slices"
	"strings"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

// Tactic proofs (§7). The proof state is a list of goals. A goal is a
// metavariable that only tactics assign: a tactic assigns the main goal a
// term, which may contain new goals. When no goals are left, the first
// goal's metavariable, instantiated, is the proof.

// goal is a goal of the proof state.
type goal struct {
	mv    *kernel.Expr // its metavariable
	scope []binding    // its local context, with names
}

// proofState is the state of a tactic block.
type proofState struct {
	goals []*goal
}

func (e *elab) goalMeta(g *goal) *meta { return e.metaOf(g.mv) }

// target returns the type that the goal g still needs.
func (e *elab) target(g *goal) *kernel.Expr { return e.instantiate(g.mv.Type()) }

// newGoal returns a goal of type target in the context scope.
func (e *elab) newGoal(target *kernel.Expr, scope []binding, pos syntax.Pos) *goal {
	ctx := make([]*kernel.Expr, len(scope))
	for i, b := range scope {
		ctx[i] = b.fvar
	}
	mv := e.addMeta(target, ctx, pos, "goal", "a goal")
	e.metaOf(mv).goal = true
	return &goal{mv: mv, scope: slices.Clone(scope)}
}

// proof elaborates a tactic block that proves goal (§7.2).
func (e *elab) proof(b *syntax.TacticBlock, target *kernel.Expr) *kernel.Expr {
	g := e.newGoal(e.instantiate(target), e.scope, b.Pos())
	st := &proofState{goals: []*goal{g}}
	e.tactics(st, b.Tactics)
	if len(st.goals) > 0 {
		d := e.c.errorf(b.End()-1, "unsolved goals")
		e.noteGoals(d, b.End()-1, st.goals)
		panic(bailout{})
	}
	return e.instantiate(g.mv)
}

// tactics runs a sequence of tactics.
func (e *elab) tactics(st *proofState, ts []syntax.Tactic) {
	for _, t := range ts {
		if len(st.goals) == 0 {
			e.fail(t.Pos(), "no goals")
		}
		e.tactic(st, t)
	}
}

// inGoal runs f with the context of g in scope.
func (e *elab) inGoal(g *goal, f func()) {
	saved := e.scope
	e.scope = slices.Clone(g.scope)
	defer func() { e.scope = saved }()
	f()
}

// close assigns the main goal the term t, and removes it.
func (e *elab) close(st *proofState, t *kernel.Expr) {
	g := st.goals[0]
	e.assign(e.goalMeta(g), t)
	st.goals = st.goals[1:]
}

// tfail reports a failing tactic, with the goals as notes, and abandons
// the declaration (§7.1).
func (e *elab) tfail(st *proofState, pos syntax.Pos, format string, args ...any) {
	d := e.c.errorf(pos, format, args...)
	e.noteGoals(d, pos, st.goals)
	panic(bailout{})
}

// tactic runs one tactic on the proof state.
func (e *elab) tactic(st *proofState, t syntax.Tactic) {
	defer e.c.at(t.Pos())()
	g := st.goals[0]
	switch t := t.(type) {
	case *syntax.Exact:
		var p *kernel.Expr
		e.inGoal(g, func() { p = e.check(t.E, e.target(g)) })
		e.close(st, p)
	case *syntax.SorryTactic:
		var p *kernel.Expr
		e.inGoal(g, func() { p, _ = e.sorry(&syntax.Sorry{Span: t.Span}, e.target(g)) })
		e.close(st, p)
	case *syntax.Intro:
		e.intro(st, t)
	case *syntax.Apply:
		e.applyTerm(st, t.E)
	case *syntax.Assumption:
		if !e.assumption(st, t.Pos()) {
			e.tfail(st, t.Pos(), "no hypothesis has the type of the target")
		}
	case *syntax.Exfalso:
		e.exfalso(st, t.Pos())
	case *syntax.Show:
		e.show(st, t.E)
	case *syntax.Rfl:
		if !e.rfl(st, t.Pos()) {
			e.tfail(st, t.Pos(), "rfl: the target is not an equation or an equivalence")
		}
	case *syntax.Revert:
		e.revert(st, t)
	case *syntax.Constructor:
		e.constructor(st, t.Pos())
	case *syntax.Left:
		e.leftRight(st, 0, t.Pos())
	case *syntax.Right:
		e.leftRight(st, 1, t.Pos())
	case *syntax.ExistsTactic:
		e.existsTactic(st, t)
	case *syntax.Contradiction:
		if !e.contradiction(st, t.Pos()) {
			e.tfail(st, t.Pos(), "no contradiction in the context")
		}
	case *syntax.Rewrite:
		e.rewrite(st, t)
	case *syntax.Unfold:
		e.unfold(st, t)
	case *syntax.Focus:
		e.focus(st, t.Block)
	case *syntax.Try:
		e.try(st, t)
	case *syntax.For:
		e.repeat(st, t.Block)
	case *syntax.All:
		e.all(st, t.Block)
	case *syntax.Calc:
		e.calcTactic(st, t)
	case *syntax.Induction:
		e.induction(st, t)
	case *syntax.Cases:
		e.casesTactic(st, t)
	case *syntax.Local:
		e.localTactic(st, t.Decl)
	case *syntax.Decide:
		e.decideTactic(st, t.Pos())
	case *syntax.Simp:
		e.simpTactic(st, t)
	case *syntax.Omega:
		e.omegaTactic(st, t.Pos())
	case *syntax.Auto:
		e.autoTactic(st, t)
	case *syntax.Clear:
		e.clearTactic(st, t)
	case *syntax.Rename:
		e.rename(st, t)
	case *syntax.Specialize:
		e.specialize(st, t)
	case *syntax.Generalize:
		e.generalize(st, t)
	case *syntax.Subst:
		e.substTactic(st, t)
	case *syntax.Injection:
		e.injection(st, t)
	case *syntax.Funext:
		e.funext(st, t)
	case *syntax.Trace:
		name := strings.ToLower(strings.TrimPrefix(fmt.Sprintf("%T", t), "*syntax."))
		e.c.unsupported(t.Pos(), name, "M14")
		panic(bailout{})
	default:
		e.fail(t.Pos(), "internal error: unknown tactic")
		panic(bailout{})
	}
}

// unsupportedLocation reports at * and |-, until M14 implements them.
func (e *elab) unsupportedLocation(l *syntax.Location) {
	if l != nil && (l.All || l.Target()) {
		e.c.unsupported(l.Pos(), "at * and |-", "M14")
		panic(bailout{})
	}
}

// noteGoals adds the goals to d, as notes at pos.
func (e *elab) noteGoals(d *diag.Diagnostic, pos syntax.Pos, goals []*goal) {
	for i, g := range goals {
		if len(goals) > 1 {
			d.Notef(pos, "goal %d of %d:", i+1, len(goals))
		}
		for _, line := range strings.Split(e.goalString(g), "\n") {
			d.Notef(pos, "%s", line)
		}
	}
}

// goalString displays a goal as in §7.1: the hypotheses, one per line,
// then the target after "|-".
func (e *elab) goalString(g *goal) string {
	var b strings.Builder
	for _, x := range g.scope {
		if x.v != nil && !e.usedVar(x.fvar) {
			continue
		}
		fmt.Fprintf(&b, "%s %s", x.name, e.str(e.instantiate(x.fvar.Type())))
		if v := x.fvar.Value(); v != nil {
			fmt.Fprintf(&b, " = %s", e.str(e.instantiate(v)))
		}
		b.WriteByte('\n')
	}
	b.WriteString("|- " + e.str(e.target(g)))
	return b.String()
}

// usedVar reports whether the variable x has been used (§6.4).
func (e *elab) usedVar(x *kernel.Expr) bool {
	_, ok := e.varUse[x.ID()]
	return ok
}
