package kernel

import "slices"

// recInfo describes an eliminator T.Rec.
type recInfo struct {
	induct   Name
	nparams  int
	nmotives int
	nminors  int
	nindices int
	k        bool // K-like: reduces on any proof of the right type
	rules    map[Name]recRule
}

// recRule is the ι-reduction rule for one constructor: rhs is
// λ(params, motives, minors, fields). minor applied to the fields and
// induction hypotheses.
type recRule struct {
	nfields int
	rhs     *Expr
}

// majorIdx returns the position of the major premise among the arguments.
func (ri *recInfo) majorIdx() int {
	return ri.nparams + ri.nmotives + ri.nminors + ri.nindices
}

// recField describes a recursive field: Π(ys). T_m(params, indices).
type recField struct {
	ys      []*Expr
	m       int
	indices []*Expr
}

// recursiveField returns the shape of field type t if it is recursive.
func (ic *indChecker) recursiveField(t *Expr) *recField {
	if !ic.mentionsGroup(t) {
		return nil
	}
	var ys []*Expr
	t = ic.whnf(t)
	for t.kind == KPi {
		y := NewFVar(t.name, t.ty)
		ys = append(ys, y)
		t = ic.whnf(instantiate1(t.body, y))
	}
	m, _ := ic.groupApp(t)
	_, args := appArgs(t)
	return &recField{ys: ys, m: m, indices: args[ic.nparams:]}
}

// ctorShape opens the fields of constructor ct, instantiated with the
// group's parameters. It returns the field variables and the indices of
// the constructor's result.
func (ic *indChecker) ctorShape(ct Ctor) ([]*Expr, []*Expr) {
	t := ct.Type
	for _, p := range ic.params {
		t = ic.ensurePi(t, ct.Type)
		t = instantiate1(t.body, p)
	}
	var fields []*Expr
	for {
		t = ic.whnf(t)
		if t.kind != KPi {
			break
		}
		x := NewFVar(t.name, t.ty)
		x.binfo = t.binfo
		fields = append(fields, x)
		t = instantiate1(t.body, x)
	}
	_, args := appArgs(t)
	return fields, args[ic.nparams:]
}

// elimOnlyAtZero reports whether the group may only be eliminated into
// Prop (spec §8.4): a type in Prop that is not a subsingleton.
func (ic *indChecker) elimOnlyAtZero() bool {
	if ic.level.isNotZero() {
		return false
	}
	if len(ic.types) > 1 || len(ic.types[0].Ctors) > 1 {
		return true
	}
	if len(ic.types[0].Ctors) == 0 {
		return false
	}
	fields, indices := ic.ctorShape(ic.types[0].Ctors[0])
	for _, f := range fields {
		if ic.isProp(f.ty) {
			continue
		}
		if !slices.ContainsFunc(indices, func(i *Expr) bool { return exprEqual(i, f) }) {
			return true
		}
	}
	return false
}

// freshLevelParam returns a level parameter name not in ps.
func freshLevelParam(ps []string) string {
	name := "u"
	for i := 1; slices.Contains(ps, name); i++ {
		name = "u_" + itoa(i)
	}
	return name
}

func itoa(i int) string {
	if i < 10 {
		return string(rune('0' + i))
	}
	return itoa(i/10) + string(rune('0'+i%10))
}

// addRecursors generates T.Rec for every type T of the group.
func (ic *indChecker) addRecursors() {
	lps := make([]*Level, len(ic.lparams))
	for i, p := range ic.lparams {
		lps[i] = LParam(p)
	}
	recParams := ic.lparams
	elim := LZero()
	if !ic.elimOnlyAtZero() {
		p := freshLevelParam(ic.lparams)
		recParams = append([]string{p}, ic.lparams...)
		elim = LParam(p)
	}
	recLps := make([]*Level, len(recParams))
	for i, p := range recParams {
		recLps[i] = LParam(p)
	}

	// Motives: C_k : Π(indices_k) (t : T_k(params, indices_k)). Sort(elim).
	motives := make([]*Expr, len(ic.types))
	majors := make([]*Expr, len(ic.types))
	for k, it := range ic.types {
		tk := App(Const(it.Name, lps...), append(slices.Clone(ic.params), ic.indices[k]...)...)
		majors[k] = NewFVar("t", tk)
		name := "motive"
		if len(ic.types) > 1 {
			name = "motive_" + itoa(k+1)
		}
		motives[k] = NewFVar(name, piOver(append(slices.Clone(ic.indices[k]), majors[k]), Sort(elim)))
	}

	// Minor premises, one per constructor of every type.
	type minorInfo struct {
		ctor   Name
		k      int
		fields []*Expr
		recs   []*recField // per field, nil if not recursive
		minor  *Expr
	}
	var minors []*minorInfo
	for k, it := range ic.types {
		for _, ct := range it.Ctors {
			fields, indices := ic.ctorShape(ct)
			mi := &minorInfo{ctor: ct.Name, k: k, fields: fields}
			var ihs []*Expr
			for _, f := range fields {
				rf := ic.recursiveField(f.ty)
				mi.recs = append(mi.recs, rf)
				if rf == nil {
					continue
				}
				ihTy := piOver(rf.ys, App(motives[rf.m], append(slices.Clone(rf.indices), App(f, rf.ys...))...))
				ihs = append(ihs, NewFVar(f.name+"_ih", ihTy))
			}
			ctorApp := App(Const(ct.Name, lps...), append(slices.Clone(ic.params), fields...)...)
			result := App(motives[k], append(slices.Clone(indices), ctorApp)...)
			mi.minor = NewFVar(ct.Name.Last(), piOver(append(slices.Clone(fields), ihs...), result))
			minors = append(minors, mi)
		}
	}
	minorVars := make([]*Expr, len(minors))
	for i, mi := range minors {
		minorVars[i] = mi.minor
	}
	// Parameters, motives, and indices are implicit, as in Lean.
	implicit := func(xs []*Expr) []*Expr {
		out := make([]*Expr, len(xs))
		for i, x := range xs {
			y := *x
			y.binfo = BImplicit
			out[i] = &y
		}
		return out
	}
	prefix := append(append(implicit(ic.params), implicit(motives)...), minorVars...)

	recName := func(k int) Name { return ic.group[k].Append("Rec") }
	for k, it := range ic.types {
		ic.decl = recName(k)
		binders := append(append(slices.Clone(prefix), implicit(ic.indices[k])...), majors[k])
		ty := piOver(binders, App(motives[k], append(slices.Clone(ic.indices[k]), majors[k])...))
		// The kernel built ty; checking it is a cheap sanity check.
		rc := newChecker(ic.env, recName(k), recParams)
		rc.checkClosed(ty)
		rc.ensureSort(rc.infer(ty), ty)

		ri := &recInfo{
			induct: it.Name, nparams: ic.nparams, nmotives: len(motives),
			nminors: len(minors), nindices: len(ic.indices[k]),
			rules: map[Name]recRule{},
		}
		for _, mi := range minors {
			if mi.k != k {
				continue
			}
			var ihs []*Expr
			for i, rf := range mi.recs {
				if rf == nil {
					continue
				}
				call := App(Const(recName(rf.m), recLps...),
					append(append(slices.Clone(prefix), rf.indices...), App(mi.fields[i], rf.ys...))...)
				ihs = append(ihs, lamOver(rf.ys, call))
			}
			rhs := lamOver(append(slices.Clone(prefix), mi.fields...), App(App(mi.minor, mi.fields...), ihs...))
			ri.rules[mi.ctor] = recRule{nfields: len(mi.fields), rhs: rhs}
		}
		ri.k = ic.level.kind == lZero && len(it.Ctors) == 1 && len(ic.types) == 1 &&
			ri.rules[it.Ctors[0].Name].nfields == 0
		ic.env.decls[recName(k)] = &Decl{kind: DRec, name: recName(k), lparams: recParams, ty: ty, rec: ri}
		ic.added = append(ic.added, recName(k))
	}
}

// reduceRec applies the ι-rule of eliminator d to args, or returns nil.
func (c *checker) reduceRec(d *Decl, f *Expr, args []*Expr) *Expr {
	ri := d.rec
	mi := ri.majorIdx()
	if len(args) <= mi {
		return nil
	}
	// K-like: the major's type decides, as in Lean, so the proof itself
	// is neither reduced nor unfolded.
	major := args[mi]
	if ri.k {
		major = c.toCtorWhenK(ri, major)
	}
	major = c.whnf(major)
	major = c.unfoldProof(ri, major)
	if major.kind == KNatLit && c.env.natReady {
		major = natLitToCtor(major)
	}
	if major.kind == KStrLit && c.env.strReady {
		major = strLitToCtor(major)
	}
	major = c.toCtorWhenStruct(ri, major)
	mf, margs := appArgs(major)
	if mf.kind != KConst {
		return nil
	}
	rule, ok := ri.rules[mf.cname]
	if !ok || len(margs) != ri.nparams+rule.nfields {
		return nil
	}
	rhs := instantiateLevelParams(rule.rhs, d.lparams, f.levels)
	r := App(rhs, args[:ri.nparams+ri.nmotives+ri.nminors]...)
	r = App(r, margs[ri.nparams:]...)
	return App(r, args[mi+1:]...)
}

// unfoldProof unfolds the theorem at the head of major, a proof eliminated
// by ri, possibly under projections, until it is a constructor
// application. Theorems unfold nowhere else (spec §8.3). This is what
// makes well-founded recursion compute: its eliminator, Acc.Rec, reduces
// only on Acc.Intro, and well-foundedness is proved by theorems. Proof
// irrelevance makes it sound: any proof of the same proposition would do.
func (c *checker) unfoldProof(ri *recInfo, major *Expr) *Expr {
	d := c.env.decls[ri.induct]
	if d == nil || d.ind == nil || d.ind.level.kind != lZero {
		return major
	}
	for {
		f, _ := appArgs(major)
		if f.kind == KConst {
			if _, ok := c.env.decls[f.cname]; ok && c.env.decls[f.cname].kind == DCtor {
				return major
			}
		}
		e, ok := c.unfoldHeadTheorem(major)
		if !ok {
			return major
		}
		major = c.whnf(e)
	}
}

// unfoldHeadTheorem unfolds the theorem at the head of e, under
// applications and projections.
func (c *checker) unfoldHeadTheorem(e *Expr) (*Expr, bool) {
	switch e.kind {
	case KConst:
		t := c.env.decls[e.cname]
		if t == nil || t.kind != DThm || len(e.levels) != len(t.lparams) {
			return e, false
		}
		return instantiateLevelParams(t.val, t.lparams, e.levels), true
	case KApp:
		f, args := appArgs(e)
		if g, ok := c.unfoldHeadTheorem(f); ok {
			return App(g, args...), true
		}
	case KProj:
		if s, ok := c.unfoldHeadTheorem(e.arg); ok {
			return Proj(e.cname, e.idx, s), true
		}
		// A field of a definition, as of an instance, may be a theorem.
		if w := c.whnf(e.arg); w != e.arg {
			if s, ok := c.unfoldHeadTheorem(w); ok {
				return Proj(e.cname, e.idx, s), true
			}
		}
	}
	return e, false
}

// toCtorWhenK replaces a proof of a K-like type, such as a == a, by the
// constructor, when the constructor has the same type.
func (c *checker) toCtorWhenK(ri *recInfo, major *Expr) *Expr {
	t := c.whnf(c.inferOnly(major))
	f, args := appArgs(t)
	if f.kind != KConst || f.cname != ri.induct || len(args) < ri.nparams {
		return major
	}
	d := c.env.decls[ri.induct]
	ctor := App(Const(d.ind.ctors[0], f.levels...), args[:ri.nparams]...)
	if !c.isDefEq(t, c.inferOnly(ctor)) {
		return major
	}
	return ctor
}
