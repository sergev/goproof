package kernel

import "slices"

// IndType describes one type of an inductive group (spec §8.4): its name,
// its type Π(params). Π(indices). Sort(ℓ), and its constructors.
type IndType struct {
	Name  Name
	Type  *Expr
	Ctors []Ctor
}

// Ctor describes a constructor: its name and its type
// Π(params). Π(fields). T(params, indices).
type Ctor struct {
	Name Name
	Type *Expr
}

// indInfo describes a type of an inductive group.
type indInfo struct {
	all      []Name // the types of the group, in order
	idx      int    // position in all
	nparams  int
	nindices int
	ctors    []Name
	level    *Level // the universe of the type
	isRec    bool   // some constructor has a recursive field
}

// ctorInfo describes a constructor.
type ctorInfo struct {
	induct  Name // the type it constructs
	idx     int  // position among the type's constructors
	nparams int
	nfields int
}

// indChecker checks one inductive group.
type indChecker struct {
	*checker
	types   []IndType
	nparams int
	group   []Name
	params  []*Expr   // free variables for the shared parameters
	indices [][]*Expr // per type: free variables for its indices
	level   *Level    // the shared universe
	added   []Name    // names added so far, removed on failure
}

// AddInductive adds an inductive group: one or more types defined together,
// sharing nparams parameters, with their constructors (spec §8.4).
func (env *Env) AddInductive(lparams []string, nparams int, types []IndType) (err error) {
	env.tail = nil
	if len(types) == 0 {
		return &Error{Msg: "empty inductive group"}
	}
	ic := &indChecker{checker: newChecker(env, types[0].Name, lparams), types: types, nparams: nparams}
	defer func() {
		if err != nil {
			for _, n := range ic.added {
				delete(env.decls, n)
			}
		}
	}()
	defer catch(&err)
	ic.checkNames()
	ic.checkTypes()
	ic.checkCtors()
	ic.addRecursors()
	env.record(Record{Kind: RecInductive, Name: types[0].Name, LevelParams: lparams, NumParams: nparams, Types: slices.Clone(types)})
	return nil
}

func (ic *indChecker) checkNames() {
	for i, p := range ic.lparams {
		if slices.Contains(ic.lparams[:i], p) {
			ic.fail("duplicate level parameter "+p, nil)
		}
	}
	if ic.nparams < 0 {
		ic.fail("negative number of parameters", nil)
	}
	var names []Name
	for _, it := range ic.types {
		ic.group = append(ic.group, it.Name)
		names = append(names, it.Name, it.Name.Append("Rec"))
		for _, ct := range it.Ctors {
			names = append(names, ct.Name)
		}
	}
	for i, n := range names {
		ic.decl = n
		if n.IsAnon() {
			ic.fail("anonymous declaration", nil)
		}
		if _, ok := ic.env.decls[n]; ok || slices.Contains(names[:i], n) {
			ic.fail("already declared", nil)
		}
	}
	ic.decl = ic.group[0]
}

// telescope opens n leading Π binders of e, reducing to expose them.
func (ic *indChecker) telescope(e *Expr, fvars []*Expr, n int) ([]*Expr, *Expr) {
	for range n {
		e = ic.ensurePi(e, e)
		x := NewFVar(e.name, e.ty)
		x.binfo = e.binfo
		fvars = append(fvars, x)
		e = instantiate1(e.body, x)
	}
	return fvars, e
}

// checkTypes checks the type formers and adds them to the environment.
func (ic *indChecker) checkTypes() {
	for k, it := range ic.types {
		ic.decl = it.Name
		ic.checkClosed(it.Type)
		ic.ensureSort(ic.infer(it.Type), it.Type)
		t := it.Type
		if k == 0 {
			ic.params, t = ic.telescope(t, nil, ic.nparams)
		} else {
			// The parameters must be the same as those of the first type.
			for _, p := range ic.params {
				t = ic.ensurePi(t, it.Type)
				if !ic.isDefEq(t.ty, p.ty) {
					ic.failMismatch("parameters differ from those of "+ic.group[0].String(), it.Type, p.ty, t.ty)
				}
				t = instantiate1(t.body, p)
			}
		}
		var idx []*Expr
		for {
			t = ic.whnf(t)
			if t.kind != KPi {
				break
			}
			x := NewFVar(t.name, t.ty)
			idx = append(idx, x)
			t = instantiate1(t.body, x)
		}
		if t.kind != KSort {
			ic.fail("type does not end in a sort", it.Type)
		}
		if k == 0 {
			ic.level = t.level
		} else if !levelEquiv(t.level, ic.level) {
			ic.fail("types of a mutual group must be in the same universe", it.Type)
		}
		ic.indices = append(ic.indices, idx)
		ic.env.decls[it.Name] = &Decl{kind: DInduct, name: it.Name, lparams: ic.lparams, ty: it.Type}
		ic.added = append(ic.added, it.Name)
	}
}

// checkCtors checks the constructors and adds them, with the type info.
func (ic *indChecker) checkCtors() {
	for k, it := range ic.types {
		info := &indInfo{
			all: ic.group, idx: k, nparams: ic.nparams,
			nindices: len(ic.indices[k]), level: ic.level,
		}
		for j, ct := range it.Ctors {
			ic.decl = ct.Name
			nfields, rec := ic.checkCtor(k, ct)
			info.ctors = append(info.ctors, ct.Name)
			info.isRec = info.isRec || rec
			ic.env.decls[ct.Name] = &Decl{
				kind: DCtor, name: ct.Name, lparams: ic.lparams, ty: ct.Type,
				ctor: &ctorInfo{induct: it.Name, idx: j, nparams: ic.nparams, nfields: nfields},
			}
			ic.added = append(ic.added, ct.Name)
		}
		ic.env.decls[it.Name].ind = info
	}
	for k := range ic.types {
		for _, other := range ic.types {
			if ic.env.decls[other.Name].ind.isRec {
				ic.env.decls[ic.group[k]].ind.isRec = true
			}
		}
	}
}

// checkCtor checks constructor ct of type k. It returns the number of
// fields and whether some field is recursive.
func (ic *indChecker) checkCtor(k int, ct Ctor) (int, bool) {
	ic.checkClosed(ct.Type)
	ic.ensureSort(ic.infer(ct.Type), ct.Type)
	t := ct.Type
	for _, p := range ic.params {
		t = ic.ensurePi(t, ct.Type)
		if !ic.isDefEq(t.ty, p.ty) {
			ic.failMismatch("constructor parameters differ from the type's", ct.Type, p.ty, t.ty)
		}
		t = instantiate1(t.body, p)
	}
	nfields, rec := 0, false
	for {
		t = ic.whnf(t)
		if t.kind != KPi {
			break
		}
		if l := ic.ensureSort(ic.infer(t.ty), t.ty); !levelGeq(ic.level, l) && !levelEquiv(ic.level, LZero()) {
			ic.failMismatch("field is in a larger universe than the type", t.ty, Sort(ic.level), Sort(l))
		}
		if ic.checkPositive(t.ty) {
			rec = true
		}
		x := NewFVar(t.name, t.ty)
		t = instantiate1(t.body, x)
		nfields++
	}
	if j, ok := ic.groupApp(t); !ok || j != k {
		ic.fail("constructor must end in its type applied to the parameters", ct.Type)
	}
	return nfields, rec
}

// mentionsGroup reports whether e refers to a type of the group.
func (ic *indChecker) mentionsGroup(e *Expr) bool {
	found := false
	forEachConst(e, func(n Name) {
		found = found || slices.Contains(ic.group, n)
	})
	return found
}

// groupApp checks that e is T(params, indices) for a type T of the group,
// with its level parameters and parameters unchanged and indices that do
// not mention the group. It returns the position of T.
func (ic *indChecker) groupApp(e *Expr) (int, bool) {
	f, args := appArgs(e)
	if f.kind != KConst {
		return 0, false
	}
	j := slices.Index(ic.group, f.cname)
	if j < 0 || len(f.levels) != len(ic.lparams) || len(args) != ic.nparams+len(ic.indices[j]) {
		return 0, false
	}
	for i, l := range f.levels {
		if l.kind != lParam || l.name != ic.lparams[i] {
			return 0, false
		}
	}
	for i, p := range ic.params {
		if !exprEqual(args[i], p) {
			return 0, false
		}
	}
	for _, a := range args[ic.nparams:] {
		if ic.mentionsGroup(a) {
			return 0, false
		}
	}
	return j, true
}

// checkPositive checks that the group occurs strictly positively in the
// field type t, and reports whether the field is recursive.
func (ic *indChecker) checkPositive(t *Expr) bool {
	if !ic.mentionsGroup(t) {
		return false
	}
	t = ic.whnf(t)
	for t.kind == KPi {
		if ic.mentionsGroup(t.ty) {
			ic.fail("non-positive occurrence of the inductive type", t)
		}
		t = ic.whnf(instantiate1(t.body, NewFVar(t.name, t.ty)))
	}
	if _, ok := ic.groupApp(t); ok {
		return true
	}
	if f := appFn(t); f.kind == KConst {
		if d := ic.env.decls[f.cname]; d != nil && d.kind == DInduct && !slices.Contains(ic.group, f.cname) {
			ic.fail("nested occurrence of the inductive type is not supported", t)
		}
	}
	ic.fail("non-positive occurrence of the inductive type", t)
	return false
}
