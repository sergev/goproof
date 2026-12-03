package elab

import (
	"slices"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// elabGroup elaborates a group of declarations and adds them to the
// environment. A recursive group here is a group of inductive types.
func (c *checker) elabGroup(g *group) {
	c.file = g.decls[0].file
	if isInductive(g.decls[0].obj) {
		c.elabInductives(g)
		return
	}
	d := g.decls[0]
	ok := false
	switch d.decl.(type) {
	case *syntax.FuncDecl, *syntax.TheoremDecl:
		c.elabDefs(g)
		return
	case *syntax.VarDecl:
		ok = c.elabVar(d)
	case *syntax.AxiomDecl:
		ok = c.elabAxiom(d)
	case *syntax.InstanceDecl:
		ok = c.elabInstance(d)
	case *syntax.TypeDecl:
		ok = c.elabAlias(d)
	}
	if ok {
		d.obj.state = stateDone
	} else {
		d.obj.state = stateFailed
	}
}

func isInductive(obj *Object) bool {
	return obj.Kind == ObjInductive || obj.Kind == ObjStruct
}

// levelParams returns the level parameters declared in a bracket list,
// which come first (§5.2), and the other parameters.
func (c *checker) levelParams(ps []*syntax.ParamDecl) ([]string, []*syntax.ParamDecl, bool) {
	var names []string
	i := 0
	for ; i < len(ps) && ps[i].Level; i++ {
		for _, id := range ps[i].Names {
			if slices.Contains(names, id.Name) {
				c.errorf(id.Pos(), "duplicate level parameter %s", id.Name)
				return nil, nil, false
			}
			names = append(names, id.Name)
		}
	}
	return names, ps[i:], true
}

// signature elaborates bracket and ordinary parameters, and brings them
// into scope. It returns them as free variables.
func (e *elab) signature(implicit, explicit []*syntax.ParamDecl) []*kernel.Expr {
	e.noDuplicates(implicit, explicit)
	e.noShadow(implicit)
	e.noShadow(explicit)
	xs := e.params(implicit, kernel.BImplicit, nil)
	return append(xs, e.params(explicit, kernel.BDefault, nil)...)
}

// declSignature elaborates the signature of a function or theorem, with
// its receiver if it is a method.
func (e *elab) declSignature(recv *syntax.Receiver, implicit, explicit []*syntax.ParamDecl) []*kernel.Expr {
	if recv != nil {
		return e.receiverSignature(recv, implicit, explicit)
	}
	return e.signature(implicit, explicit)
}

// add adds a declaration to the environment. The elaborator has checked
// it already, so a rejection is a bug.
func (e *elab) add(pos syntax.Pos, err error) {
	if err != nil {
		e.c.stopIfInterrupted(err)
		if strict {
			panic(err)
		}
		e.fail(pos, "internal error: the kernel rejected the declaration: %v", err)
	}
}

// strict makes internal errors panic, in tests.
var strict = false

// closed checks that terms going to the kernel have no free variables,
// and in particular no metavariables.
func (e *elab) closed(pos syntax.Pos, ts ...*kernel.Expr) {
	for _, t := range ts {
		if t.HasFVar() || len(e.levelMetas(t)) > 0 {
			if strict {
				panic("elab: a free variable or metavariable reaches the kernel: " + e.str(t))
			}
			e.fail(pos, "internal error: a metavariable reaches the kernel")
		}
	}
}

// isProp reports whether the type ty, the type of x, is a proposition.
func (e *elab) isProp(x syntax.Node, ty *kernel.Expr) bool {
	return kernel.LevelEquiv(e.sortOf(x, ty), kernel.LZero())
}

// member is a function or theorem being elaborated, alone or in a
// recursive group (§6.5, §6.6, §6.9).
type member struct {
	di      *declInfo
	e       *elab
	thm     bool
	lps     []string
	xs      []*kernel.Expr // its parameters
	binders []*kernel.Expr // its variables and parameters
	r       *kernel.Expr   // its result type, or statement
	ty      *kernel.Expr   // Π(binders). r, closed
	val     *kernel.Expr   // λ(binders). body: closed, but for the group's locals
	fvar    *kernel.Expr   // stands for it in the bodies of its group

	dec     *syntax.Decreasing
	measure *kernel.Expr // its measure, λ(binders). m after the body
	mty     *kernel.Expr // the type of the measure
}

// elabDefs elaborates a group of functions and theorems: first all
// signatures, then the bodies, in which the members of a recursive group
// are locals. Then it adds them, compiling recursion away.
func (c *checker) elabDefs(g *group) {
	var ms []*member
	for _, d := range g.decls {
		if m := c.defSignature(d); m != nil {
			ms = append(ms, m)
		}
	}
	failAll := func() {
		for _, d := range g.decls {
			d.obj.state = stateFailed
		}
	}
	if len(ms) < len(g.decls) {
		failAll()
		return
	}
	if g.recursive {
		for _, m := range ms[1:] {
			if !slices.Equal(m.lps, ms[0].lps) {
				c.errorf(m.di.obj.Pos, "the declarations of a recursive group must have the same universe levels: %s has %s, %s has %s",
					ms[0].di.obj.Name, levelList(ms[0].lps), m.di.obj.Name, levelList(m.lps))
				failAll()
				return
			}
		}
		if c.groupLocals == nil {
			c.groupLocals = map[*Object]*kernel.Expr{}
		}
		for _, m := range ms {
			m.fvar = kernel.NewLocal(m.di.obj.Name, kernel.BDefault, m.ty)
			c.groupLocals[m.di.obj] = m.fvar
		}
		c.recOccs = map[uint64]recOcc{}
		defer func() { c.recOccs = nil }()
	}
	ok := true
	for _, m := range ms {
		ok = c.defBody(m) && ok
	}
	for _, m := range ms {
		delete(c.groupLocals, m.di.obj)
	}
	if !ok {
		failAll()
		return
	}
	if !g.recursive {
		ok = c.addMembers(ms)
	} else {
		ok = c.addRecursive(ms)
	}
	for _, d := range g.decls {
		if ok {
			d.obj.state = stateDone
		} else {
			d.obj.state = stateFailed
		}
	}
	if ok {
		c.equations(ms)
	}
}

func levelList(lps []string) string {
	if len(lps) == 0 {
		return "none"
	}
	return "[" + strings.Join(lps, ", ") + "]"
}

// defSignature elaborates the signature of a function or theorem. Its
// parameters stay in scope for the body.
func (c *checker) defSignature(di *declInfo) *member {
	c.file = di.file
	var recv *syntax.Receiver
	var sig *syntax.Signature
	var result syntax.Expr
	m := &member{di: di}
	switch d := di.decl.(type) {
	case *syntax.FuncDecl:
		recv, sig, result, m.dec = d.Recv, d.Sig, d.Result, d.Decreasing
	case *syntax.TheoremDecl:
		recv, sig, result, m.thm, m.dec = d.Recv, d.Sig, d.Statement, true, d.Decreasing
	}
	own, implicit, ok := c.levelParams(sig.Implicit)
	if !ok {
		return nil
	}
	e, ok := c.declElab(di, own)
	if !ok {
		return nil
	}
	m.e = e
	ok = e.protect(func() {
		e.pushVars()
		m.xs = e.declSignature(recv, implicit, sig.Explicit)
		m.r, _ = e.typ(result)
		vs, lps := e.include(e.finish(e.piOver(m.xs, m.r))[0]) // the signature is settled before the body
		name := di.obj.Name
		if !m.thm && e.isProp(result, m.r) {
			e.fail(di.obj.Pos, "the result type of %s is a proposition: use theorem, not func", name)
		}
		if m.thm && !e.isProp(result, m.r) {
			e.fail(di.obj.Pos, "the statement of %s is not a proposition", name)
		}
		m.lps = append(lps, own...)
		m.binders = append(vs, m.xs...)
		m.ty = e.finish(e.piOver(m.binders, m.r))[0]
		e.closed(di.obj.Pos, m.ty)
		if m.dec != nil {
			m.measure, m.mty = e.measureExpr(m.dec.Measure)
			ts := e.finish(m.measure, m.mty)
			m.measure, m.mty = ts[0], ts[1]
		}
	})
	if !ok {
		return nil
	}
	return m
}

// defBody elaborates the body of a function or theorem.
func (c *checker) defBody(m *member) bool {
	c.file = m.di.file
	e := m.e
	errs := c.diags.Len()
	return e.protect(func() {
		var body *kernel.Expr
		key := ""
		switch d := m.di.decl.(type) {
		case *syntax.FuncDecl:
			body = e.block(d.Body, m.r)
		case *syntax.TheoremDecl:
			if m.fvar == nil { // not recursive: the proof is a term
				key = c.proofKey(m.di)
				c.pkg.proofs[m.di.obj.KName] = "" // reached, no proof yet
				if val := c.reusedProof(m, key); val != nil {
					e.pop(len(m.xs))
					m.val = val
					c.pkg.proofs[m.di.obj.KName] = key
					c.reuseInfo(m.di, d.Body.Pos())
					return
				}
			}
			mark := c.proofMark()
			body = e.proof(d.Body, m.r)
			c.recordProof(m.di, d.Body.Pos(), mark)
		}
		e.pop(len(m.xs))
		ts := e.finish(e.piOver(m.binders, m.r), e.lamOver(m.binders, body))
		e.bodyOnly(m.di.obj.Pos, ts[1], m.lps)
		m.ty, m.val = ts[0], ts[1]
		if key != "" && c.diags.Len() == errs {
			c.pkg.proofs[m.di.obj.KName] = key
		}
		if m.measure != nil {
			m.measure = e.lamOver(m.binders, m.measure)
		}
	})
}

// addMembers adds members that do not call each other, except through
// constants already added.
func (c *checker) addMembers(ms []*member) bool {
	ok := true
	for _, m := range ms {
		ok = m.e.protect(func() {
			pos := m.di.obj.Pos
			m.e.closed(pos, m.ty, m.val)
			if m.thm {
				m.e.add(pos, c.addTheorem(m.di.obj.KName, m.lps, m.ty, m.val))
			} else {
				m.e.add(pos, c.addDefinition(m.di.obj.KName, m.lps, m.ty, m.val))
			}
		}) && ok
	}
	return ok
}

// addRecursive adds the members of a recursive group. The conservative
// dependency order (§6.2) may have joined declarations that do not call
// each other, so the group is split by the calls that the bodies make;
// each part that is not recursive is added as it is.
func (c *checker) addRecursive(ms []*member) bool {
	index := map[*Object]int{}
	for i, m := range ms {
		index[m.di.obj] = i
	}
	n := len(ms)
	edges := make([][]int, n)
	self := make([]bool, n)
	for i, m := range ms {
		for _, j := range c.callees(m.val, index) {
			edges[i] = append(edges[i], j)
			self[i] = self[i] || i == j
		}
	}
	comp := tarjan(n, edges)
	ncomp := 0
	for _, k := range comp {
		ncomp = max(ncomp, k+1)
	}
	parts := make([][]*member, ncomp)
	for i, k := range comp {
		parts[k] = append(parts[k], ms[i])
	}
	// Members added so far become constants in the others.
	ls := make([]*kernel.Level, len(ms[0].lps))
	for i, p := range ms[0].lps {
		ls[i] = kernel.LParam(p)
	}
	added := map[*Object]*kernel.Expr{}
	ok := true
	for _, part := range parts {
		for _, m := range part {
			m.val = c.replaceCalls(m.val, added)
		}
		i := slices.Index(ms, part[0])
		switch {
		case len(part) == 1 && !self[i]:
			ok = c.addMembers(part) && ok
		case slices.ContainsFunc(part, func(m *member) bool { return m.dec != nil }):
			ok = c.compileWF(part) && ok
		default:
			ok = c.compileRecursion(part) && ok
		}
		for _, m := range part {
			added[m.di.obj] = kernel.Const(m.di.obj.KName, ls...)
		}
		if ok && (len(part) > 1 || self[i]) {
			for _, m := range part {
				m.val = c.replaceCalls(m.val, added)
				m.di.obj.recursive = true
			}
			c.leafEquations(part, slices.ContainsFunc(part, func(m *member) bool { return m.dec != nil }))
		}
	}
	return ok
}

// callees returns the members, by index, that t calls.
func (c *checker) callees(t *kernel.Expr, index map[*Object]int) []int {
	var out []int
	forEachExpr(t, func(x *kernel.Expr) bool {
		if x.Kind() == kernel.KFVar {
			if o, ok := c.recOccs[x.ID()]; ok && !slices.Contains(out, index[o.obj]) {
				out = append(out, index[o.obj])
			}
		}
		return x.HasFVar()
	})
	return out
}

// replaceCalls replaces the uses of the members in consts by the
// constants.
func (c *checker) replaceCalls(t *kernel.Expr, consts map[*Object]*kernel.Expr) *kernel.Expr {
	if len(consts) == 0 {
		return t
	}
	return mapExpr(t, map[*kernel.Expr]*kernel.Expr{}, func(x *kernel.Expr) *kernel.Expr {
		if x.Kind() == kernel.KFVar {
			if o, ok := c.recOccs[x.ID()]; ok && consts[o.obj] != nil {
				return consts[o.obj]
			}
		}
		return nil
	}, nil)
}

// addDef adds a definition: λxs. val of type Πxs. ty.
func (e *elab) addDef(di *declInfo, lps []string, xs []*kernel.Expr, ty, val *kernel.Expr) {
	ts := e.finish(e.piOver(xs, ty), e.lamOver(xs, val))
	pos := di.obj.Pos
	e.bodyOnly(pos, ts[1], lps)
	e.closed(pos, ts...)
	e.add(pos, e.c.addDefinition(di.obj.KName, lps, ts[0], ts[1]))
}

// elabAxiom elaborates an axiom.
func (c *checker) elabAxiom(di *declInfo) bool {
	d := di.decl.(*syntax.AxiomDecl)
	own, implicit, ok := c.levelParams(d.Sig.Implicit)
	if !ok {
		return false
	}
	e, ok := c.declElab(di, own)
	return ok && e.protect(func() {
		e.pushVars()
		xs := e.declSignature(d.Recv, implicit, d.Sig.Explicit)
		t, _ := e.typ(d.Type)
		e.pop(len(xs))
		ty := e.finish(e.piOver(xs, t))[0]
		vs, lps := e.include(ty)
		ty = e.finish(e.piOver(append(vs, xs...), t))[0]
		e.closed(d.Name.Pos(), ty)
		e.add(d.Name.Pos(), c.addAxiom(di.obj.KName, append(lps, own...), ty))
	})
}

// elabAlias elaborates a type alias into a definition, which the
// elaborator unfolds where it is used (§6.7.1). The aliased type counts
// as its signature.
func (c *checker) elabAlias(di *declInfo) bool {
	d := di.decl.(*syntax.TypeDecl)
	own, params, ok := c.levelParams(d.Params)
	if !ok {
		return false
	}
	e, ok := c.declElab(di, own)
	return ok && e.protect(func() {
		e.pushVars()
		xs := e.signature(params, nil)
		t, l := e.typ(d.Spec.(*syntax.Alias).Type)
		e.pop(len(xs))
		vs, lps := e.include(e.finish(e.lamOver(xs, t))[0])
		e.addDef(di, append(lps, own...), append(vs, xs...), kernel.Sort(l), t)
	})
}
