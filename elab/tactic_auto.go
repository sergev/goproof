package elab

import (
	"fmt"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// auto (§7.8) is a depth-first search with backtracking: each step is a
// tactic, and a step that leaves goals must close them within the depth.

// maxAutoDepth bounds the nesting of the steps of auto.
const maxAutoDepth = 5

// autoLemma is a lemma listed after auto: a constant, instantiated afresh
// at each use, or a term.
type autoLemma struct {
	obj  *Object
	term *kernel.Expr
}

type autoRun struct {
	e      *elab
	st     *proofState
	pos    syntax.Pos
	lemmas []autoLemma
	split  map[uint64]bool // hypotheses destructured already
	log    []string        // with -v: the steps tried, at each depth
	more   int             // the lines past maxVerboseNotes
}

// autoTactic runs auto.
func (e *elab) autoTactic(st *proofState, t *syntax.Auto) {
	if t.Options != nil {
		e.tfail(st, t.Options[0].Pos(), "options of auto are not implemented yet")
	}
	a := &autoRun{e: e, st: st, pos: t.Pos(), split: map[uint64]bool{}}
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
	if !a.solve(maxAutoDepth) {
		notes := a.log
		if a.more > 0 {
			notes = append(notes, fmt.Sprintf("… and %d more", a.more))
		}
		e.tfailNotes(st, t.Pos(), notes, "auto could not prove the goal (depth %d)", maxAutoDepth)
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
	// With -v, a line of the steps tried, filled in when they are known.
	var tried []string
	if e.c.conf.Verbose {
		if len(a.log) < maxVerboseNotes {
			i := len(a.log)
			a.log = append(a.log, "")
			indent := strings.Repeat("  ", maxAutoDepth-depth)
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
		closes("contradiction", func() bool { return e.contradiction(st, a.pos) }) {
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
		if l.obj != nil {
			lname = l.obj.Name
		} else if l.term != nil {
			lname = e.str(l.term)
		}
		if step("apply "+lname, func() {
			f, ty := l.term, (*kernel.Expr)(nil)
			if l.obj != nil {
				d, _ := e.c.env.Lookup(l.obj.KName)
				var ls []*kernel.Level
				for _, p := range d.LevelParams() {
					ls = append(ls, e.newLevelMeta(a.pos, p, "a level of "+l.obj.Name))
				}
				f = kernel.Const(l.obj.KName, ls...)
				ty = e.typeOfConst(f)
			} else {
				ty = e.instantiate(e.inferType(a.pos, f))
			}
			e.applyExpr(st, f, ty, a.pos)
		}) {
			return true
		}
	}
	return false
}
