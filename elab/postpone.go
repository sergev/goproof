package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// pending is an expression whose elaboration waits for its expected type
// to be known: it stands as a metavariable meanwhile.
type pending struct {
	x        syntax.Expr
	expected *kernel.Expr
	m        *kernel.Expr
	scope    []binding
}

// isMetaHead reports whether the type t is not known yet: nil, or a
// metavariable at its head.
func (e *elab) isMetaHead(pos syntax.Pos, t *kernel.Expr) bool {
	if t == nil {
		return false
	}
	f, _ := kernel.AppArgs(e.whnf(pos, t))
	m := e.metaOf(f)
	return m != nil && m.val == nil
}

// postpone elaborates x later, when the type expected is known.
func (e *elab) postpone(x syntax.Expr, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	m := e.newMeta(expected, x.Pos(), "_", "the value")
	e.pending = append(e.pending, pending{x, expected, m, slices.Clone(e.scope)})
	return m, expected
}

// resume elaborates the pending expressions whose types are known now.
// With final, it elaborates all of them, as they are.
func (e *elab) resume(final bool) {
	if e.resuming {
		return
	}
	e.resuming = true
	defer func() { e.resuming = false }()
	for progress := true; progress; {
		progress = false
		for i := 0; i < len(e.pending); i++ {
			p := e.pending[i]
			if !final && e.isMetaHead(p.x.Pos(), p.expected) {
				continue
			}
			e.pending = slices.Delete(e.pending, i, i+1)
			i--
			progress = true
			saved, savedFinal := e.scope, e.final
			e.scope, e.final = p.scope, final
			t := e.check(p.x, e.instantiate(p.expected))
			e.scope, e.final = saved, savedFinal
			if !e.unify(p.x.Pos(), p.m, t) {
				e.fail(p.x.Pos(), "internal error: cannot assign a postponed term")
			}
		}
	}
}

// finish completes a declaration's terms: it elaborates what is pending,
// settles the postponed constraints, and reports the metavariables that
// remain. It returns the terms instantiated.
func (e *elab) finish(ts ...*kernel.Expr) []*kernel.Expr {
	e.synthInstances(false)
	e.resume(true)
	e.synthInstances(true)
	e.solvePostponed()
	if e.failed {
		panic(bailout{}) // the rest may be caused by the errors
	}
	out := make([]*kernel.Expr, len(ts))
	var ms []*meta
	var ls []*lmeta
	for i, t := range ts {
		out[i] = e.instantiate(t)
		for _, m := range e.metas(out[i]) {
			if !slices.Contains(ms, m) {
				ms = append(ms, m)
			}
		}
		for _, l := range e.levelMetas(out[i]) {
			if !slices.Contains(ls, l) {
				ls = append(ls, l)
			}
		}
	}
	// A metavariable whose type has another one is reported through it.
	failed := false
	for _, m := range ms {
		inType := false
		for _, n := range e.metas(m.fvar.Type()) {
			inType = inType || (n != m && slices.Contains(ms, n))
		}
		if !inType {
			e.c.errorf(m.pos, "cannot infer %s", m.what)
			failed = true
		}
	}
	if !failed {
		for _, l := range ls {
			if l.hint != "" {
				e.c.errorf(l.pos, "cannot determine %s: give it as %s", l.what, l.hint)
			} else {
				e.c.errorf(l.pos, "cannot determine %s", l.what)
			}
			failed = true
		}
	}
	if failed {
		panic(bailout{})
	}
	return out
}
