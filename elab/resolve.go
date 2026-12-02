package elab

import (
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// Instance resolution (§6.8). An instance-implicit argument is a
// metavariable with a pending problem, solved once the class's arguments
// are known, and at the latest at the end of the declaration. The search
// is depth-first, with backtracking.

// maxInstanceDepth bounds the nesting of instance parameters.
const maxInstanceDepth = 32

// instProblem is a pending instance problem.
type instProblem struct {
	m     *kernel.Expr // the metavariable
	pos   syntax.Pos
	scope []binding
}

// implicitMeta returns a metavariable for the implicit parameter pi of
// the function f, with an instance problem if it is instance-implicit.
// Its origin names both, for errors (Appendix B).
func (e *elab) implicitMeta(pi *kernel.Expr, pos syntax.Pos, f *kernel.Expr) *kernel.Expr {
	what := "the implicit argument " + pi.Name()
	switch pi.Info() {
	case kernel.BInstImplicit:
		what = "the instance argument " + pi.Name()
	case kernel.BDefault:
		what = "the argument " + pi.Name()
	}
	if f != nil {
		h, _ := kernel.AppArgs(e.instantiate(f))
		what += " of " + e.str(h)
	}
	m := e.newMeta(pi.Type(), pos, pi.Name(), what)
	if pi.Info() == kernel.BInstImplicit {
		e.instProblems = append(e.instProblems, instProblem{m, pos, slices.Clone(e.scope)})
	}
	return m
}

// synthInstances solves the pending problems whose goals are known. With
// final, it solves them all, or reports them.
func (e *elab) synthInstances(final bool) {
	for progress := true; progress; {
		progress = false
		for i := 0; i < len(e.instProblems); i++ {
			p := e.instProblems[i]
			// Solved, unless only raised over locals (prepare in meta.go):
			// then its value is a metavariable applied to them.
			if h, _ := kernel.AppArgs(e.instantiate(p.m)); e.metaOf(h) == nil {
				e.instProblems = slices.Delete(e.instProblems, i, i+1)
				i--
				continue
			}
			goal := e.instantiate(p.m.Type())
			if !final && e.hasMeta(goal) {
				continue
			}
			r := &resolver{e: e, scope: p.scope, pos: p.pos}
			t := e.cachedInstance(goal)
			if t == nil {
				t = r.resolve(goal, 0)
				if t != nil && r.ambiguous == "" && !e.hasMeta(goal) && !t.HasFVar() {
					e.instCache = append(e.instCache, [2]*kernel.Expr{goal, t})
				}
			}
			if t == nil && !final {
				continue // reported at the end, if it stays unsolved
			}
			e.instProblems = slices.Delete(e.instProblems, i, i+1)
			i--
			progress = true
			switch {
			case r.ambiguous != "":
				e.c.errorf(p.pos, "%s", r.ambiguous)
				e.failed = true
			case t != nil:
				if !e.unify(p.pos, p.m, t) {
					e.c.errorf(p.pos, "the instance %s does not fit %s", e.str(t), e.str(goal))
					e.failed = true
				}
			case r.tooDeep:
				e.c.errorf(p.pos, "the search for an instance of %s exceeds the depth limit (%d)", e.str(goal), maxInstanceDepth)
				e.failed = true
			default:
				e.c.errorf(p.pos, "cannot find an instance of %s", e.str(goal))
				e.failed = true
			}
		}
	}
}

// cachedInstance returns the instance found before for goal in this
// declaration, or nil. Only closed instances are kept, as a local
// instance may be out of scope elsewhere.
func (e *elab) cachedInstance(goal *kernel.Expr) *kernel.Expr {
	if e.hasMeta(goal) {
		return nil
	}
	for _, c := range e.instCache {
		if kernel.Equal(c[0], goal) {
			return c[1]
		}
	}
	return nil
}

// resolver is one search.
type resolver struct {
	e         *elab
	scope     []binding
	pos       syntax.Pos
	tooDeep   bool
	ambiguous string
}

// candidate is an instance to try.
type candidate struct {
	obj      *Object      // a declared instance, or nil for a local
	local    *kernel.Expr // a local instance
	priority int
	generic  bool // has parameters
	rank     int  // 0 for the current package, more for packages further upstream
	pkg      *Package
}

// candidates returns the instances that may give the class, in the order
// of §6.8, but for derivation, which resolve tries after.
func (r *resolver) candidates() []candidate {
	e := r.e
	var out []candidate
	for i := len(r.scope) - 1; i >= 0; i-- {
		x := r.scope[i].fvar
		if x != nil && e.metaOf(x) == nil && e.classOf(e.instantiate(x.Type())) != nil {
			out = append(out, candidate{local: x, priority: 1 << 30})
		}
	}
	var declared []candidate
	for _, p := range e.c.instancePackages() {
		for _, in := range p.pkg.Instances {
			d, ok := e.c.env.Lookup(in.Obj.KName)
			if !ok {
				continue
			}
			declared = append(declared, candidate{obj: in.Obj, priority: in.Priority, generic: d.Type().Kind() == kernel.KPi, rank: p.rank, pkg: p.pkg})
		}
	}
	slices.SortStableFunc(declared, func(a, b candidate) int {
		switch {
		case a.priority != b.priority:
			return b.priority - a.priority
		case a.generic != b.generic:
			if a.generic {
				return 1
			}
			return -1
		}
		return a.rank - b.rank
	})
	// Among generic instances of a priority, a strict special case comes
	// first, as Monoid[List[Pair[A, B]]] before Monoid[List[C]].
	for i := 1; i < len(declared); i++ {
		for j := i; j > 0; j-- {
			a, b := declared[j-1], declared[j]
			if a.priority != b.priority || !a.generic || !b.generic || !e.c.moreSpecific(b.obj, a.obj) {
				break
			}
			declared[j-1], declared[j] = b, a
		}
	}
	return append(out, declared...)
}

// rankedPackage is a package whose instances are candidates.
type rankedPackage struct {
	pkg  *Package
	rank int
}

// instancePackages returns the current package, the packages it imports
// directly or not, and the prelude, ranked by how far upstream they are.
func (c *checker) instancePackages() []rankedPackage {
	out := []rankedPackage{{c.pkg, 0}}
	seen := map[*Package]bool{c.pkg: true}
	level := []*Package{}
	for _, p := range c.importsInOrder() {
		level = append(level, p)
	}
	for rank := 1; len(level) > 0; rank++ {
		var next []*Package
		for _, p := range level {
			if seen[p] {
				continue
			}
			seen[p] = true
			out = append(out, rankedPackage{p, rank})
			next = append(next, p.imports...)
		}
		level = next
	}
	if u := c.conf.Universe; u != nil && !seen[u] {
		out = append(out, rankedPackage{u, len(out) + 1})
	}
	return out
}

// instantiate returns the term of a candidate and its type, with the
// parameters of a declared instance as metavariables, and the instance
// parameters among them as subgoals.
func (r *resolver) instantiate(c candidate) (*kernel.Expr, *kernel.Expr, []*kernel.Expr) {
	e := r.e
	if c.local != nil {
		return c.local, e.instantiate(c.local.Type()), nil
	}
	d, _ := e.c.env.Lookup(c.obj.KName)
	var ls []*kernel.Level
	for _, p := range d.LevelParams() {
		ls = append(ls, e.newLevelMeta(r.pos, p, "a level of "+c.obj.Name))
	}
	t := kernel.Const(c.obj.KName, ls...)
	ty := kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), ls)
	var subs []*kernel.Expr
	for ty.Kind() == kernel.KPi {
		m := e.addMeta(ty.Type(), ctxOf(r.scope), r.pos, ty.Name(), "a parameter of "+c.obj.Name)
		if ty.Info() == kernel.BInstImplicit {
			subs = append(subs, m)
		}
		t, ty = kernel.App(t, m), kernel.Instantiate(ty.Body(), m)
	}
	return t, ty, subs
}

// resolve returns an instance of goal, or nil.
func (r *resolver) resolve(goal *kernel.Expr, depth int) *kernel.Expr {
	e := r.e
	if depth > maxInstanceDepth {
		r.tooDeep = true
		return nil
	}
	if e.classOf(goal) == nil {
		return nil
	}
	cands := r.candidates()
	// Declared before derived (§6.8, rule 2): among candidates of a
	// priority, matches of the candidates themselves first, then of the
	// structures they embed.
	for i := 0; i < len(cands); {
		j := i + 1
		for j < len(cands) && cands[j].priority == cands[i].priority {
			j++
		}
		for _, derived := range []bool{false, true} {
			for k := i; k < j; k++ {
				if t := r.try(cands[k], goal, depth, derived); t != nil {
					r.checkAmbiguity(cands[k+1:], cands[k], goal, depth, derived)
					return t
				}
			}
		}
		i = j
	}
	// A decidable proposition whose definitions unfold to one with an
	// instance, as evens().Has(4) to 4 % 2 == 0.
	if f, args := kernel.AppArgs(goal); isPrelude(f, "Decidable") && len(args) == 1 && !e.hasMeta(args[0]) {
		if w := e.whnf(r.pos, args[0]); !kernel.Equal(w, args[0]) {
			return r.resolve(kernel.App(f, w), depth+1)
		}
	}
	return nil
}

// try returns the instance of goal that the candidate c gives, directly
// or, if derived, through embedding, or nil.
func (r *resolver) try(c candidate, goal *kernel.Expr, depth int, derived bool) *kernel.Expr {
	e := r.e
	mk := e.mark()
	t, ty, subs := r.instantiate(c)
	alts := []ancestor{{ty, t}}
	if derived {
		alts = e.ancestors(r.pos, ty, t)
	}
	for _, a := range alts {
		if !e.keysMatch(a.typ, goal) || !r.unifyPending(a.typ, goal, subs, depth) {
			continue
		}
		ok := true
		for _, s := range subs {
			if m := e.metaOf(s); m != nil && e.metaValue(m) != nil {
				continue
			}
			sg := e.instantiate(s.Type())
			st := r.resolve(sg, depth+1)
			if st == nil || !e.unify(r.pos, s, st) {
				ok = false
				break
			}
		}
		if ok && !e.hasMeta(e.instantiate(a.term)) {
			return e.instantiate(a.term)
		}
		e.undo(mk)
	}
	e.undo(mk)
	return nil
}

// unifyPending unifies the class application a with goal. Where an
// argument does not unify, as Preorder.LE(?p) with TaskLE, it first
// resolves the instance parameters subs that the earlier arguments have
// determined, so that their members unfold, and tries the argument again.
func (r *resolver) unifyPending(a, goal *kernel.Expr, subs []*kernel.Expr, depth int) bool {
	e := r.e
	mk := e.mark()
	if e.unify(r.pos, a, goal) {
		return true
	}
	e.undo(mk)
	if len(subs) == 0 {
		return false
	}
	fa, as := kernel.AppArgs(e.instantiate(a))
	fb, bs := kernel.AppArgs(e.instantiate(goal))
	if len(as) != len(bs) || !e.unify(r.pos, fa, fb) {
		return false
	}
	for i := range as {
		if e.unify(r.pos, as[i], bs[i]) {
			continue
		}
		progress := false
		for _, s := range subs {
			m := e.metaOf(s)
			if m == nil || e.metaValue(m) != nil {
				continue
			}
			sg := e.instantiate(s.Type())
			if e.hasMeta(sg) {
				continue
			}
			st := r.resolve(sg, depth+1)
			if st == nil || !e.unify(r.pos, s, st) {
				return false
			}
			progress = true
		}
		if !progress || !e.unify(r.pos, as[i], bs[i]) {
			return false
		}
	}
	return true
}

// checkAmbiguity reports, as r.ambiguous, a later candidate that the rules
// do not order after c and that also gives goal: one of the same
// priority and specificity, from a package neither upstream nor
// downstream of c's.
func (r *resolver) checkAmbiguity(rest []candidate, c candidate, goal *kernel.Expr, depth int, derived bool) {
	if c.obj == nil || c.pkg == nil {
		return
	}
	for _, d := range rest {
		if d.obj == nil || d.priority != c.priority || d.generic != c.generic || d.pkg == c.pkg ||
			d.pkg.dependsOn(c.pkg) || c.pkg.dependsOn(d.pkg) || r.e.c.moreSpecific(c.obj, d.obj) {
			continue
		}
		mk := r.e.mark()
		t := r.try(d, goal, depth, derived)
		r.e.undo(mk)
		if t != nil {
			r.ambiguous = "ambiguous instances of " + r.e.str(goal) + ": " + c.obj.KName.String() + " and " + d.obj.KName.String() +
				"; declare an instance here that refers to one of them"
			return
		}
	}
}

// dependsOn reports whether p imports q, directly or not.
func (p *Package) dependsOn(q *Package) bool {
	seen := map[*Package]bool{}
	var walk func(p *Package) bool
	walk = func(p *Package) bool {
		if seen[p] {
			return false
		}
		seen[p] = true
		for _, i := range p.imports {
			if i == q || walk(i) {
				return true
			}
		}
		return false
	}
	return walk(p)
}
