package elab

import (
	"fmt"
	"math/big"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// auto (§7.8) is a depth-first search with backtracking: each step is a
// tactic, and a step that leaves goals must close them within the depth.

// The depth of auto: by default, and at most, with depth: n.
const (
	defaultAutoDepth = 5
	maxAutoDepth     = 20
)

// autoLemma is a lemma listed after auto, or a hint (§6.10): a constant,
// instantiated afresh at each use, or a term.
type autoLemma struct {
	obj  *Object
	name kernel.Name // a hint
	term *kernel.Expr
}

type autoRun struct {
	e      *elab
	st     *proofState
	pos    syntax.Pos
	lemmas []autoLemma
	depth  int
	split  map[uint64]bool // hypotheses destructured already
	failed map[string]int  // goals that failed, up to the names of locals, at a depth
	log    []string        // with -v: the steps tried, at each depth
	more   int             // the lines past maxVerboseNotes
}

// autoTactic runs auto.
func (e *elab) autoTactic(st *proofState, t *syntax.Auto) {
	a := &autoRun{e: e, st: st, pos: t.Pos(), depth: defaultAutoDepth, split: map[uint64]bool{}, failed: map[string]int{}}
	for _, o := range t.Options {
		if o.Key.Name == "depth" {
			lit, ok := o.Value.(*syntax.IntLit)
			if !ok || lit.Value.Cmp(big.NewInt(1)) < 0 || lit.Value.Cmp(big.NewInt(maxAutoDepth)) > 0 {
				e.tfail(st, o.Value.Pos(), "auto: depth must be a literal from 1 to %d", maxAutoDepth)
			}
			a.depth = int(lit.Value.Int64())
		}
	}
	g := st.goals[0]
	for _, x := range t.Lemmas {
		if obj := e.simpObject(x); obj != nil && (obj.Kind == ObjTheorem || obj.Kind == ObjAxiom || obj.Kind == ObjCtor) {
			a.lemmas = append(a.lemmas, autoLemma{obj: obj})
			continue
		}
		var h *kernel.Expr
		e.inGoal(g, func() { h, _ = e.elab(x, nil) })
		a.lemmas = append(a.lemmas, autoLemma{term: e.instantiate(h)})
	}
	for _, n := range e.c.autoSet() {
		a.lemmas = append(a.lemmas, autoLemma{name: n})
	}
	if !a.solve(a.depth) {
		notes := a.log
		if a.more > 0 {
			notes = append(notes, fmt.Sprintf("… and %d more", a.more))
		}
		e.tfailNotes(st, t.Pos(), notes, "auto could not prove the goal (depth %d)", a.depth)
	}
}

// solve closes the main goal, and the goals its steps make, or reports
// false with the proof state as it was.
func (a *autoRun) solve(depth int) bool {
	e, st := a.e, a.st
	e.c.poll()
	if depth < 0 || len(st.goals) == 0 {
		return false
	}
	g := st.goals[0]
	target := e.target(g)
	// A goal that failed at this depth or a greater one fails again.
	key := a.goalKey(g)
	if d, ok := a.failed[key]; ok && d >= depth {
		if e.c.conf.Verbose && len(a.log) < maxVerboseNotes {
			a.log = append(a.log, fmt.Sprintf("%sdepth %d: |- %s: failed before", strings.Repeat("  ", a.depth-depth), depth, e.str(target)))
		}
		return false
	}
	ok := a.search(g, target, depth)
	if !ok {
		a.failed[key] = max(a.failed[key], depth)
	}
	return ok
}

// goalKey identifies a goal up to the names of its locals: its context
// and target, printed with the locals renamed by their positions.
func (a *autoRun) goalKey(g *goal) string {
	e := a.e
	var b strings.Builder
	var olds, news []*kernel.Expr
	rename := func(t *kernel.Expr) *kernel.Expr {
		return kernel.Instantiate(kernel.Abstract(e.instantiate(t), olds...), news...)
	}
	for i, x := range g.scope {
		if x.fvar == nil {
			continue
		}
		ty := rename(x.fvar.Type())
		fmt.Fprintf(&b, "%s; ", e.str(ty))
		olds = append(olds, x.fvar)
		news = append(news, kernel.NewLocal(fmt.Sprintf("_%d", i), kernel.BDefault, ty))
	}
	b.WriteString("|- " + e.str(rename(e.target(g))))
	return b.String()
}

// search tries the steps on the goal g.
func (a *autoRun) search(g *goal, target *kernel.Expr, depth int) bool {
	e, st := a.e, a.st
	// With -v, a line of the steps tried, filled in when they are known.
	var tried []string
	if e.c.conf.Verbose {
		if len(a.log) < maxVerboseNotes {
			i := len(a.log)
			a.log = append(a.log, "")
			indent := strings.Repeat("  ", a.depth-depth)
			defer func() {
				a.log[i] = fmt.Sprintf("%sdepth %d: |- %s: tried %s", indent, depth, e.str(target), strings.Join(tried, ", "))
			}()
		} else {
			a.more++
		}
	}
	// step runs f, then closes the goals it left in place of the main
	// one, each at a smaller depth.
	step := func(name string, f func()) bool {
		tried = append(tried, name)
		n := len(st.goals)
		return e.attempt(st, func() {
			f()
			for range len(st.goals) - n + 1 {
				if !a.solve(depth - 1) {
					panic(bailout{})
				}
			}
		})
	}
	// Steps that close the goal.
	closes := func(name string, f func() bool) bool {
		tried = append(tried, name)
		return e.attempt(st, func() {
			if !f() {
				panic(bailout{})
			}
		})
	}
	if closes("assumption", func() bool { return e.assumption(st, a.pos) }) || closes("rfl", func() bool { return e.rfl(st, a.pos) }) ||
		closes("contradiction", func() bool { return e.contradiction(st, a.pos) }) ||
		e.symmLemma(e.instantiate(target)) != "" && closes("symm", func() bool { return e.assumptionSymm(st, a.pos) }) {
		return true
	}
	if target.Kind() == kernel.KPi {
		return step("intro", func() { e.introOne(st, "", a.pos) })
	}
	if !target.HasFVar() && closes("decide", func() bool { e.decideTactic(st, a.pos); return true }) {
		return true
	}
	if closes("omega", func() bool { e.omegaTactic(st, a.pos); return true }) {
		return true
	}
	f, _ := kernel.AppArgs(e.whnf(a.pos, target))
	switch {
	case isPrelude(f, "And"), isPrelude(f, "Iff"), isPrelude(f, "True"):
		if step("constructor", func() { e.constructor(st, a.pos) }) {
			return true
		}
	case isPrelude(f, "Or"):
		if step("left", func() { e.leftRight(st, 0, a.pos) }) || step("right", func() { e.leftRight(st, 1, a.pos) }) {
			return true
		}
	}
	// Destructure a conjunction or an existential among the hypotheses.
	for i := len(g.scope) - 1; i >= 0; i-- {
		h := g.scope[i].fvar
		if h == nil || a.split[h.ID()] || e.metaOf(h) != nil {
			continue
		}
		hf, _ := kernel.AppArgs(e.whnf(a.pos, e.instantiate(h.Type())))
		if !isPrelude(hf, "And") && !isPrelude(hf, "Exists") {
			continue
		}
		a.split[h.ID()] = true
		name := g.scope[i].name
		ok := step("cases "+name, func() {
			e.casesTactic(st, &syntax.Cases{Span: syntax.Span{From: a.pos, To: a.pos}, E: &syntax.Name{Span: syntax.Span{From: a.pos, To: a.pos}, Name: name}})
		})
		delete(a.split, h.ID())
		if ok {
			return true
		}
	}
	// Apply a hypothesis or a listed lemma.
	for i := len(g.scope) - 1; i >= 0; i-- {
		h := g.scope[i].fvar
		if h == nil || e.metaOf(h) != nil {
			continue
		}
		if ty := e.whnf(a.pos, e.instantiate(h.Type())); ty.Kind() != kernel.KPi {
			continue
		}
		if step("apply "+g.scope[i].name, func() { e.applyExpr(st, h, e.instantiate(h.Type()), a.pos) }) {
			return true
		}
	}
	for _, l := range a.lemmas {
		lname := "a lemma"
		switch {
		case l.obj != nil:
			lname = l.obj.Name
		case l.term != nil:
			lname = e.str(l.term)
		default:
			lname = l.name.Last()
		}
		if step("apply "+lname, func() {
			f, ty := l.term, (*kernel.Expr)(nil)
			if name := l.name; l.obj != nil || !name.IsAnon() {
				if l.obj != nil {
					name = l.obj.KName
				}
				d, _ := e.c.env.Lookup(name)
				var ls []*kernel.Level
				for _, p := range d.LevelParams() {
					ls = append(ls, e.newLevelMeta(a.pos, p, "a level of "+name.Last()))
				}
				f = kernel.Const(name, ls...)
				ty = e.typeOfConst(f)
			} else {
				ty = e.instantiate(e.inferType(a.pos, f))
			}
			e.applyExpr(st, f, ty, a.pos)
		}) {
			return true
		}
	}
	// Last, simp, if it closes the goal.
	n := len(st.goals)
	return closes("simp", func() bool {
		e.simpTactic(st, &syntax.Simp{Span: syntax.Span{From: a.pos, To: a.pos}})
		return len(st.goals) < n
	})
}
