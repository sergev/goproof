package elab

import (
	"slices"

	"goproof/syntax"
)

// The combinators (§7.7).

// focus runs a block on the main goal alone, which it must close.
func (e *elab) focus(st *proofState, b *syntax.TacticBlock) {
	sub := &proofState{goals: st.goals[:1:1]}
	e.tactics(sub, b.Tactics)
	if len(sub.goals) > 0 {
		d := e.c.errorf(b.End()-1, "unsolved goals")
		e.noteGoals(d, b.End()-1, sub.goals)
		panic(bailout{})
	}
	st.goals = st.goals[1:]
}

// try runs a block, and if it fails, restores the state and runs the
// alternative, if any.
func (e *elab) try(st *proofState, t *syntax.Try) {
	if e.attempt(st, func() { e.tactics(st, t.Block.Tactics) }) {
		return
	}
	switch alt := t.OrElse.(type) {
	case *syntax.Try:
		e.try(st, alt)
	case *syntax.Focus:
		e.tactics(st, alt.Block.Tactics)
	}
}

// maxRepeat bounds the runs of a for block.
const maxRepeat = 1000

// repeat runs a block until it fails or changes nothing.
func (e *elab) repeat(st *proofState, b *syntax.TacticBlock) {
	for range maxRepeat {
		before, trail := slices.Clone(st.goals), len(e.mctx.trail)
		if len(st.goals) == 0 || !e.attempt(st, func() { e.tactics(st, b.Tactics) }) {
			return
		}
		if slices.Equal(before, st.goals) && len(e.mctx.trail) == trail {
			return
		}
	}
}

// all runs a block on every goal, in order.
func (e *elab) all(st *proofState, b *syntax.TacticBlock) {
	var goals []*goal
	for _, g := range st.goals {
		sub := &proofState{goals: []*goal{g}}
		e.tactics(sub, b.Tactics)
		goals = append(goals, sub.goals...)
	}
	st.goals = goals
}
