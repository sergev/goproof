package elab

import (
	"math/big"
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// snapshot is a proof state to go back to.
type snapshot struct {
	probs   []instProblem
	goals   []*goal
	mk      mark
	diags   int
	failed  bool
	pending []pending
}

func (e *elab) save(st *proofState) snapshot {
	return snapshot{slices.Clone(e.instProblems), slices.Clone(st.goals), e.mark(), e.c.diags.Len(), e.failed, slices.Clone(e.pending)}
}

func (e *elab) restore(st *proofState, s snapshot) {
	st.goals = s.goals
	e.undo(s.mk)
	e.c.diags.Truncate(s.diags)
	e.failed = s.failed
	e.pending = s.pending
	e.instProblems = s.probs
}

// attempt runs f on the proof state. If f fails, or reports an error, it
// restores the state and returns false.
func (e *elab) attempt(st *proofState, f func()) bool {
	s := e.save(st)
	errs := e.c.diags.ErrorCount()
	if e.protect(f) && e.c.diags.ErrorCount() == errs {
		return true
	}
	e.restore(st, s)
	return false
}

// targetInductive returns the inductive type of the main goal's target,
// after unfolding, or false.
func (e *elab) targetInductive(st *proofState, pos syntax.Pos) (kernel.InductiveInfo, *kernel.Expr, []*kernel.Expr, bool) {
	t := e.whnf(pos, e.target(st.goals[0]))
	f, args := kernel.AppArgs(t)
	if f.Kind() == kernel.KConst {
		if d, ok := e.c.env.Lookup(f.ConstName()); ok {
			if ii, ok := d.Inductive(); ok {
				return ii, f, args, true
			}
		}
	}
	return kernel.InductiveInfo{}, nil, nil, false
}

// applyCtor applies the constructor c of the target's type f.
func (e *elab) applyCtor(st *proofState, f *kernel.Expr, c kernel.Name, pos syntax.Pos) {
	k := kernel.Const(c, f.Levels()...)
	e.applyExpr(st, k, e.typeOfConst(k), pos)
}

// constructor applies the first constructor whose result matches.
func (e *elab) constructor(st *proofState, pos syntax.Pos) {
	ii, f, _, ok := e.targetInductive(st, pos)
	if !ok {
		e.tfail(st, pos, "constructor: the target %s is not an inductive type", e.str(e.target(st.goals[0])))
	}
	for _, c := range ii.Ctors {
		if e.attempt(st, func() { e.applyCtor(st, f, c, pos) }) {
			return
		}
	}
	e.tfail(st, pos, "constructor: no constructor of %s matches the target", e.str(f))
}

// leftRight applies the first or the second of two constructors.
func (e *elab) leftRight(st *proofState, i int, pos syntax.Pos) {
	ii, f, _, ok := e.targetInductive(st, pos)
	if !ok || len(ii.Ctors) != 2 {
		e.tfail(st, pos, "the target %s is not of a type with two constructors", e.str(e.target(st.goals[0])))
	}
	e.applyCtor(st, f, ii.Ctors[i], pos)
}

// existsTactic supplies witnesses for an existential target, then tries rfl.
func (e *elab) existsTactic(st *proofState, t *syntax.ExistsTactic) {
	for _, w := range t.Witnesses {
		g := st.goals[0]
		_, f, args, ok := e.targetInductive(st, w.Pos())
		if !ok || !isPrelude(f, "Exists") || len(args) != 2 {
			e.tfail(st, w.Pos(), "exists: the target %s is not an existential", e.str(e.target(g)))
		}
		var v *kernel.Expr
		e.inGoal(g, func() { v = e.check(w, args[0]) })
		body := headBeta(args[1], []*kernel.Expr{v})
		ng := e.newGoal(body, g.scope, w.Pos())
		e.assign(e.goalMeta(g), kernel.App(preludeConst("Exists.Intro", f.Levels()...), args[0], args[1], v, ng.mv))
		st.goals[0] = ng
	}
	e.attempt(st, func() { e.rfl(st, t.Pos()) })
}

// contradiction closes the main goal if its context is contradictory
// (§7.4).
func (e *elab) contradiction(st *proofState, pos syntax.Pos) bool {
	g := st.goals[0]
	target := e.target(g)
	u := e.sortOf(&syntax.Name{}, target)
	absurd := func(p *kernel.Expr) {
		h := kernel.NewLocal("h", kernel.BDefault, preludeConst("False"))
		e.close(st, kernel.App(preludeConst("False.Rec", u), kernel.LamOver([]*kernel.Expr{h}, target), p))
	}
	for i := len(g.scope) - 1; i >= 0; i-- {
		h := g.scope[i].fvar
		ty := e.whnf(pos, h.Type())
		f, args := kernel.AppArgs(ty)
		switch {
		case isPrelude(f, "False"):
			absurd(h)
			return true
		case ty.Kind() == kernel.KPi && isPrelude(e.whnf(pos, ty.Body()), "False") && !ty.Body().HasLooseBVars():
			// !P with a proof of P, or a != a.
			d := ty.Type()
			if df, dargs := kernel.AppArgs(e.whnf(pos, d)); isPrelude(df, "Eq") && len(dargs) == 3 && e.isDefEq(pos, dargs[1], dargs[2]) {
				absurd(kernel.App(h, kernel.App(preludeConst("Eq.Refl", df.Levels()...), dargs[0], dargs[1])))
				return true
			}
			for _, b := range g.scope {
				if b.fvar != h && e.isDefEq(pos, b.fvar.Type(), d) {
					absurd(kernel.App(h, b.fvar))
					return true
				}
			}
		case isPrelude(f, "Eq") && len(args) == 3:
			if p := e.distinctLits(args, h, pos); p != nil {
				absurd(p)
				return true
			}
			if p := e.noConfusion(args, h, target, u, pos); p != nil {
				e.close(st, p)
				return true
			}
		}
	}
	return false
}

// distinctLits proves False from h: a == b, where a and b are different
// Nat literals, by Nat.NeOfBeqFalse, which the kernel checks by
// computing Nat.Beq. Otherwise nil.
func (e *elab) distinctLits(eq []*kernel.Expr, h *kernel.Expr, pos syntax.Pos) *kernel.Expr {
	if !isPrelude(e.whnf(pos, eq[0]), "Nat") {
		return nil
	}
	a, b := e.whnf(pos, eq[1]), e.whnf(pos, eq[2])
	if a.Kind() != kernel.KNatLit || b.Kind() != kernel.KNatLit || a.Nat().Cmp(b.Nat()) == 0 {
		return nil
	}
	refl := kernel.App(preludeConst("Eq.Refl", kernel.LNum(1)), preludeConst("Bool"), preludeConst("Bool.false"))
	return kernel.App(preludeConst("Nat.NeOfBeqFalse"), a, b, refl, h)
}

// noConfusion proves target from h: a == b, where a and b are different
// constructors, or returns nil.
func (e *elab) noConfusion(eq []*kernel.Expr, h, target *kernel.Expr, u *kernel.Level, pos syntax.Pos) *kernel.Expr {
	ca, cb := e.ctorHead(pos, eq[1]), e.ctorHead(pos, eq[2])
	if ca == nil || cb == nil || *ca == *cb {
		return nil
	}
	return e.noConfusionApp(eq, h, target, u, pos)
}

// noConfusionApp is T.NoConfusion(target, a, b, h), of type
// T.NoConfusionType(target, a, b), for h: a == b, or nil.
func (e *elab) noConfusionApp(eq []*kernel.Expr, h, target *kernel.Expr, u *kernel.Level, pos syntax.Pos) *kernel.Expr {
	tf, targs := kernel.AppArgs(e.whnf(pos, eq[0]))
	if tf.Kind() != kernel.KConst {
		return nil
	}
	n := tf.ConstName().Append("NoConfusion")
	if _, ok := e.c.env.Lookup(n); !ok {
		return nil
	}
	args := append(slices.Clone(targs), target, eq[1], eq[2], h)
	return kernel.App(kernel.Const(n, append([]*kernel.Level{u}, tf.Levels()...)...), args...)
}

// ctorHead returns the constructor at the head of t after unfolding, or
// nil. A numeral is Zero or Succ.
func (e *elab) ctorHead(pos syntax.Pos, t *kernel.Expr) *kernel.Name {
	t = e.whnf(pos, t)
	if t.Kind() == kernel.KNatLit {
		n := kernel.MkName(preludePath, "Nat", "Zero")
		if t.Nat().Cmp(big.NewInt(0)) > 0 {
			n = kernel.MkName(preludePath, "Nat", "Succ")
		}
		return &n
	}
	f, _ := kernel.AppArgs(t)
	if f.Kind() != kernel.KConst {
		return nil
	}
	if d, ok := e.c.env.Lookup(f.ConstName()); ok {
		if _, ok := d.Ctor(); ok {
			n := f.ConstName()
			return &n
		}
	}
	return nil
}
