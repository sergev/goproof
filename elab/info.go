package elab

import (
	"slices"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

// Info collects what the elaborator found at spans of the source, for an
// editor (doc/Editor.md §7). Config.Info asks for it; the package keeps it.
type Info struct {
	// Tactics are the tactics run, and the tactic blocks of proofs, each
	// after those inside it.
	Tactics []TacticInfo
	// decls are the spans of the theorems whose tactics are recorded, for
	// a later check that takes their proofs over (reuse.go).
	decls map[kernel.Name]syntax.Span
}

// TacticInfo is a tactic or a tactic block, with the goals before and
// after it, as tactic errors print them (§7.1). A tactic that failed, or
// reported an error, is marked; one that stopped has no goals after it.
type TacticInfo struct {
	syntax.Span
	Before, After []string
	Failed        bool
}

// goalStrings prints goals for Info.
func (e *elab) goalStrings(goals []*goal) []string {
	out := make([]string, len(goals))
	for i, g := range goals {
		out[i] = e.goalString(g)
	}
	return out
}

// recordTactic records a tactic run on st, if Config.Info is set, and
// returns a function to call when it is done, with the state after it,
// or nil if it failed.
func (e *elab) recordTactic(span syntax.Span, st *proofState) func(after *proofState) {
	info := e.c.conf.Info
	if info == nil || !span.From.IsValid() {
		return func(*proofState) {}
	}
	before := e.goalStrings(st.goals)
	n := e.c.diags.Len()
	return func(after *proofState) {
		ti := TacticInfo{Span: span, Before: before}
		if after == nil {
			ti.Failed = true
		} else {
			ti.After = e.goalStrings(after.goals)
			// An error in a term of the tactic, from which elaboration
			// went on.
			ti.Failed = slices.ContainsFunc(e.c.diags.Since(n), func(d *diag.Diagnostic) bool { return d.Severity == diag.Error })
		}
		info.Tactics = append(info.Tactics, ti)
	}
}

// recordProof notes the span of a theorem whose tactics were recorded.
func (c *checker) recordProof(di *declInfo) {
	if info := c.conf.Info; info != nil {
		if info.decls == nil {
			info.decls = map[kernel.Name]syntax.Span{}
		}
		info.decls[di.obj.KName] = syntax.Span{From: di.decl.Pos(), To: di.decl.End()}
	}
}

// reuseInfo records the tactics of a theorem whose proof was taken over
// from the previous check, from its records there, moved to the new
// position of the theorem, whose text is the same.
func (c *checker) reuseInfo(di *declInfo) {
	info, prev := c.conf.Info, c.conf.Prev
	if info == nil || prev == nil || prev.Info == nil {
		return
	}
	old, ok := prev.Info.decls[di.obj.KName]
	if !ok {
		return
	}
	delta := di.decl.Pos() - old.From
	for _, ti := range prev.Info.Tactics {
		if ti.From >= old.From && ti.To <= old.To {
			ti.From += delta
			ti.To += delta
			info.Tactics = append(info.Tactics, ti)
		}
	}
	c.recordProof(di)
}

// runRecorded runs tactics on st, recorded as one tactic over span: a
// proof's block, or the clause of a case.
func (e *elab) runRecorded(span syntax.Span, st *proofState, ts []syntax.Tactic) {
	if e.c.conf.Info == nil {
		e.tactics(st, ts)
		return
	}
	done := e.recordTactic(span, st)
	defer func() {
		if r := recover(); r != nil {
			done(nil)
			panic(r)
		}
	}()
	e.tactics(st, ts)
	done(st)
}
