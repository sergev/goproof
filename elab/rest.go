package elab

import (
	"goproof/kernel"
	"goproof/syntax"
)

// The arguments that "..." leaves (§5.4): holes, of which the proofs are
// proved from the hypotheses.

// hole is an argument that "..." left.
type hole struct {
	m, ty *kernel.Expr
	pos   syntax.Pos // of the ...
	what  string
}

func hasEllipsis(args []syntax.Expr) bool {
	if len(args) == 0 {
		return false
	}
	_, ok := args[len(args)-1].(*syntax.Ellipsis)
	return ok
}

// restArgs applies f to holes for the remaining explicit parameters of
// its type, as written: a result that unfolds to a function is not
// taken apart.
func (e *elab) restArgs(hx syntax.Expr, h *head, el *syntax.Ellipsis, f, fty *kernel.Expr, holes *[]hole) (*kernel.Expr, *kernel.Expr) {
	fname := "the function"
	if h.obj != nil {
		fname = h.obj.Name
	}
	for {
		f, fty = e.implicitArgs(hx, f, fty, nil)
		pi := e.instantiate(fty)
		if pi.Kind() != kernel.KPi || pi.Info() != kernel.BDefault {
			return f, fty
		}
		what := "argument " + pi.Name() + " of " + fname
		m := e.newMeta(pi.Type(), el.Pos(), "_", what)
		*holes = append(*holes, hole{m, pi.Type(), el.Pos(), what})
		f, fty = apply(f, m), kernel.Instantiate(pi.Body(), m)
	}
}

// proveHoles proves the holes that are proofs, now that the arguments
// are elaborated; their proofs may determine the other holes, which must
// be inferred by then.
func (e *elab) proveHoles(holes []hole) {
	assigned := func(h hole) bool { return e.metaValue(e.metaOf(h.m)) != nil }
	for _, h := range holes {
		if assigned(h) {
			continue
		}
		ty := e.instantiate(h.ty)
		if !e.isPropType(h.pos, ty) || e.proveFromContext(h.pos, h.m, ty) {
			continue
		}
		if p := e.saturateProve(h.pos, ty); p == nil || !e.unify(h.pos, h.m, p) {
			e.fail(h.pos, "cannot prove %s, the %s, from the hypotheses with saturate", e.str(ty), h.what)
		}
	}
	for _, h := range holes {
		if !assigned(h) {
			e.fail(h.pos, "cannot infer the %s: give the arguments up to it", h.what)
		}
	}
}

// isPropType reports whether ty is a proposition.
func (e *elab) isPropType(pos syntax.Pos, ty *kernel.Expr) bool {
	s := e.whnf(pos, e.inferType(pos, ty))
	return s.Kind() == kernel.KSort && kernel.LevelEquiv(s.SortLevel(), kernel.LZero())
}

// proveFromContext assigns m, of the proposition ty, a hypothesis in
// scope, a part of a conjunction, or a symmetric equation or inequation.
func (e *elab) proveFromContext(pos syntax.Pos, m, ty *kernel.Expr) bool {
	fs := e.contextFacts(pos)
	for i := len(fs) - 1; i >= 0; i-- {
		mk := e.mark()
		if e.unify(pos, fs[i].ty, ty) && e.unify(pos, m, fs[i].proof) {
			return true
		}
		e.undo(mk)
	}
	return false
}

// fact is a proof and the proposition it proves.
type fact struct {
	proof, ty *kernel.Expr
}

// maxFactDepth bounds the splitting of nested conjunctions.
const maxFactDepth = 16

// contextFacts returns the hypotheses in scope, with their conjunctions
// split, after unfolding, and the symmetric forms of their equations and
// inequations.
func (e *elab) contextFacts(pos syntax.Pos) []fact {
	var out []fact
	var add func(p, t *kernel.Expr, depth int)
	add = func(p, t *kernel.Expr, depth int) {
		out = append(out, fact{p, t})
		if s, ok := e.symmFact(pos, p, t); ok {
			out = append(out, s)
		}
		if depth >= maxFactDepth {
			return
		}
		w := e.whnf(pos, t)
		if f, args := kernel.AppArgs(w); isPrelude(f, "And") && len(args) == 2 {
			and := f.ConstName()
			add(kernel.Proj(and, 0, p), e.instantiate(args[0]), depth+1)
			add(kernel.Proj(and, 1, p), e.instantiate(args[1]), depth+1)
		}
	}
	for _, b := range e.scope {
		x := b.fvar
		if x == nil || e.metaOf(x) != nil {
			continue
		}
		ty := e.instantiate(x.Type())
		if e.isPropType(pos, ty) {
			add(x, ty, 0)
		}
	}
	return out
}

// symmFact returns the symmetric form of a fact a == b or a != b.
func (e *elab) symmFact(pos syntax.Pos, p, t *kernel.Expr) (fact, bool) {
	if f, args := kernel.AppArgs(t); isPrelude(f, "Eq") && len(args) == 3 {
		ls := f.Levels()
		return fact{
			kernel.App(preludeConst("Eq.Symm", ls...), args[0], args[1], args[2], p),
			kernel.App(preludeConst("Eq", ls...), args[0], args[2], args[1]),
		}, true
	}
	eq := t
	if f, args := kernel.AppArgs(t); isPrelude(f, "Not") && len(args) == 1 {
		eq = args[0]
	} else if t.Kind() == kernel.KPi && isPrelude(t.Body(), "False") {
		eq = t.Type()
	} else {
		return fact{}, false
	}
	f, args := kernel.AppArgs(eq)
	if !isPrelude(f, "Eq") || len(args) != 3 {
		return fact{}, false
	}
	ls := f.Levels()
	return fact{
		kernel.App(preludeConst("NeSymm", ls...), args[0], args[1], args[2], p),
		kernel.App(preludeConst("Not"), kernel.App(preludeConst("Eq", ls...), args[0], args[2], args[1])),
	}, true
}

// restPattern returns the pattern of a destructuring "a, b, ... := v"
// (§7.3), from the type ty of v: the names go along the components of
// nested && and exists, and the rest is taken apart all the way, its
// parts named after the witnesses of exists and h1, h2, … for the
// others, the first names free in the goal g.
func (e *elab) restPattern(st *proofState, g *goal, ty *kernel.Expr, names []*syntax.Ident, pos syntax.Pos) syntax.Pattern {
	span := syntax.Span{From: pos, To: pos}
	taken := map[string]bool{}
	for _, b := range g.scope {
		taken[b.name] = true
	}
	for _, id := range names {
		taken[id.Name] = true
	}
	name := func(id *syntax.Ident) syntax.Pattern {
		if id.Name == "_" {
			return &syntax.WildPat{Span: syntax.Span{From: id.Pos(), To: id.End()}}
		}
		return &syntax.NamePat{Span: syntax.Span{From: id.Pos(), To: id.End()}, Name: &syntax.Path{Parts: []*syntax.Ident{id}}}
	}
	fresh := func(base string, numbered bool) syntax.Pattern {
		n := base
		if numbered {
			for i := 1; ; i++ {
				if n = base + itoa(i); !taken[n] {
					break
				}
			}
		} else {
			for taken[n] {
				n += "'"
			}
		}
		taken[n] = true
		return name(&syntax.Ident{NamePos: pos, Name: n})
	}
	// parts returns the two components of t, a conjunction or an
	// existential, with the witness's local for the latter.
	parts := func(t *kernel.Expr) (left, right, witness *kernel.Expr, ok bool) {
		f, args := kernel.AppArgs(e.whnf(pos, t))
		switch {
		case isPrelude(f, "And") && len(args) == 2:
			return e.instantiate(args[0]), e.instantiate(args[1]), nil, true
		case isPrelude(f, "Exists") && len(args) == 2:
			p := e.whnf(pos, e.instantiate(args[1]))
			if p.Kind() != kernel.KLam {
				return nil, nil, nil, false
			}
			x := kernel.NewLocal(p.Name(), kernel.BDefault, p.Type())
			return nil, kernel.Instantiate(p.Body(), x), x, true
		}
		return nil, nil, nil, false
	}
	var all func(t *kernel.Expr, depth int) syntax.Pattern
	all = func(t *kernel.Expr, depth int) syntax.Pattern {
		l, r, x, ok := parts(t)
		if !ok || depth >= maxFactDepth {
			return fresh("h", true)
		}
		var first syntax.Pattern
		if x != nil {
			first = fresh(x.Name(), false)
		} else {
			first = all(l, depth+1)
		}
		return &syntax.AnonPat{Span: span, Elems: []syntax.Pattern{first, all(r, depth+1)}}
	}
	var named func(t *kernel.Expr, names []*syntax.Ident) syntax.Pattern
	named = func(t *kernel.Expr, names []*syntax.Ident) syntax.Pattern {
		if len(names) == 0 {
			return all(t, 0)
		}
		_, r, _, ok := parts(t)
		if !ok {
			if len(names) > 1 {
				e.tfail(st, names[1].Pos(), "too many names: %s has no more parts", e.str(t))
			}
			return name(names[0])
		}
		return &syntax.AnonPat{Span: span, Elems: []syntax.Pattern{name(names[0]), named(r, names[1:])}}
	}
	return named(ty, names)
}
