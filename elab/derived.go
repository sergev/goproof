package elab

import (
	"fmt"
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// Derived constants of inductive types (spec §8.4), built from T.Rec as
// in Lean 4 and checked by the kernel like any definition:
//
//	T.CasesOn          the eliminator without induction hypotheses
//	T.Below            the results of recursion on the smaller values
//	T.BRecOn           course-of-values recursion
//	T.NoConfusionType  what an equation between constructors implies
//	T.NoConfusion      its proof
//
// Types in Prop, and types that eliminate only into Prop, get only
// CasesOn.

// derivedNames are the names that every inductive type reserves.
var derivedNames = []string{"CasesOn", "Below", "BRecOn", "NoConfusionType", "NoConfusion"}

// coreNames are the prelude types that derived constants use.
var coreNames = []string{"PUnit", "PProd", "Eq", "HEq"}

// coreReady reports whether the prelude types of derived constants are in
// the environment.
func (c *checker) coreReady() bool {
	for _, n := range coreNames {
		if _, ok := c.env.Lookup(kernel.MkName(preludePath, n)); !ok {
			return false
		}
	}
	return true
}

// deriveGroup generates the derived constants of an inductive group, with
// objs its types, or queues them until the prelude has declared what they
// need.
func (c *checker) deriveGroup(objs []*Object) {
	c.pendingDerived = append(c.pendingDerived, objs)
	c.flushDerived()
}

func (c *checker) flushDerived() {
	if !c.coreReady() {
		return
	}
	for len(c.pendingDerived) > 0 {
		objs := c.pendingDerived[0]
		c.pendingDerived = c.pendingDerived[1:]
		names, err := c.deriveConstants(objs[0].KName)
		if err != nil {
			if strict {
				panic(err)
			}
			c.errorf(objs[0].Pos, "internal error: deriving the constants of %s: %v", objs[0].Name, err)
		}
		for _, obj := range objs {
			for _, n := range derivedNames {
				kn := obj.KName.Append(n)
				if !slices.Contains(names, kn) {
					if m := obj.Members[n]; m != nil && m.Kind == ObjFunc {
						delete(obj.Members, n)
					}
					continue
				}
				if obj.Members == nil {
					obj.Members = map[string]*Object{}
				}
				m := obj.Members[n]
				if m == nil {
					m = &Object{Name: n, KName: kn, Parent: obj, Pos: obj.Pos}
					obj.Members[n] = m
				}
				m.Kind, m.state = ObjFunc, stateDone
			}
		}
	}
}

// reserveDerived reserves the names of the derived constants in the
// namespace of a type being declared.
func (c *checker) reserveDerived(obj *Object) {
	for _, n := range derivedNames {
		c.member(obj, ObjFunc, &syntax.Ident{NamePos: obj.Pos, Name: n})
	}
}

// deriver builds the derived constants of one inductive group.
type deriver struct {
	c     *checker
	env   *kernel.Env
	tc    *kernel.TypeChecker
	group []kernel.Name
	rps   []string        // the eliminator's level parameters
	tls   []*kernel.Level // the types' level parameters, as levels
	elim  *kernel.Level   // the eliminator's universe parameter, or 0
	large bool            // eliminates into any universe
	level *kernel.Level   // the universe of the types

	// The binders of the eliminators: the parameters, motives, and
	// minor premises are shared by the group.
	params []*kernel.Expr
	motive []*kernel.Expr
	minors []*kernel.Expr
	minorK []int // the type each minor premise belongs to
	minorC []kernel.Name
	canon  []canon
	idx    [][]*kernel.Expr // the indices of each type
	major  []*kernel.Expr   // the major premise of each type

	added []kernel.Name
}

// deriveConstants adds the derived constants of the inductive group of t, and
// returns their names.
func (c *checker) deriveConstants(t kernel.Name) (names []kernel.Name, err error) {
	d := &deriver{c: c, env: c.env}
	defer func() {
		if r := recover(); r != nil {
			e, ok := r.(error)
			if !ok {
				panic(r)
			}
			names, err = d.added, e
		}
	}()
	d.init(t)
	for k := range d.group {
		d.casesOn(k)
	}
	if !d.large || kernel.LevelEquiv(d.level, kernel.LZero()) {
		return d.added, nil
	}
	for k := range d.group {
		d.below(k)
	}
	for k := range d.group {
		d.brecOn(k)
	}
	for k := range d.group {
		d.noConfusionType(k)
		d.noConfusion(k)
	}
	return d.added, nil
}

func (d *deriver) lookup(n kernel.Name) *kernel.Decl {
	decl, ok := d.env.Lookup(n)
	if !ok {
		panic(fmt.Errorf("%s is not declared", n))
	}
	return decl
}

func (d *deriver) init(t kernel.Name) {
	ii, _ := d.lookup(t).Inductive()
	d.group = ii.All
	d.level = ii.Level
	tps := d.lookup(t).LevelParams()
	for _, p := range tps {
		d.tls = append(d.tls, kernel.LParam(p))
	}
	for k, n := range d.group {
		rec := d.lookup(n.Append("Rec"))
		ri, _ := rec.Rec()
		if k == 0 {
			d.rps = rec.LevelParams()
			d.large = len(d.rps) > len(tps)
			d.elim = kernel.LZero()
			if d.large {
				d.elim = kernel.LParam(d.rps[0])
			}
			xs, _ := open(rec.Type(), ri.NumParams+ri.NumMotives+ri.NumMinors)
			d.params = xs[:ri.NumParams]
			d.motive = xs[ri.NumParams : ri.NumParams+ri.NumMotives]
			d.minors = xs[ri.NumParams+ri.NumMotives:]
		}
		ty := instantiatePis(rec.Type(), d.prefix())
		ys, _ := open(ty, -1)
		d.idx = append(d.idx, ys[:len(ys)-1])
		d.major = append(d.major, ys[len(ys)-1])
		ii, _ := d.lookup(n).Inductive()
		for _, c := range ii.Ctors {
			d.minorK = append(d.minorK, k)
			d.minorC = append(d.minorC, c)
		}
	}
	for i, m := range d.minors {
		c, _ := d.lookup(d.minorC[i]).Ctor()
		var cn canon
		t := m.Type()
		cn.fields, t = open(t, c.NumFields)
		cn.ihs, t = open(t, -1)
		_, args := kernel.AppArgs(t)
		cn.indices, cn.ctorApp = args[:len(args)-1], args[len(args)-1]
		d.canon = append(d.canon, cn)
	}
	d.tc = d.env.NewTypeChecker(d.rps)
}

func (d *deriver) prefix() []*kernel.Expr {
	return append(append(slices.Clone(d.params), d.motive...), d.minors...)
}

// open opens the first n binders of a Π-type, or all of them if n < 0,
// as fresh locals.
func open(t *kernel.Expr, n int) ([]*kernel.Expr, *kernel.Expr) {
	var xs []*kernel.Expr
	for t.Kind() == kernel.KPi && n != 0 {
		x := kernel.NewLocal(t.Name(), t.Info(), t.Type())
		xs = append(xs, x)
		t = kernel.Instantiate(t.Body(), x)
		n--
	}
	return xs, t
}

// instantiatePis instantiates the leading Π binders of t with args.
func instantiatePis(t *kernel.Expr, args []*kernel.Expr) *kernel.Expr {
	for range args {
		t = t.Body()
	}
	return kernel.Instantiate(t, args...)
}

// replace substitutes vs for the locals xs in t.
func replace(t *kernel.Expr, xs, vs []*kernel.Expr) *kernel.Expr {
	return kernel.Instantiate(kernel.Abstract(t, xs...), vs...)
}

// fresh returns copies of the locals xs with binder info bi, with the
// types of later ones referring to the copies.
func fresh(xs []*kernel.Expr, bi kernel.BinderInfo) []*kernel.Expr {
	out := make([]*kernel.Expr, len(xs))
	for i, x := range xs {
		out[i] = kernel.NewLocal(x.Name(), bi, replace(x.Type(), xs[:i], out[:i]))
	}
	return out
}

func cat(xss ...[]*kernel.Expr) []*kernel.Expr {
	var out []*kernel.Expr
	for _, xs := range xss {
		out = append(out, xs...)
	}
	return out
}

func (d *deriver) name(k int, s string) kernel.Name { return d.group[k].Append(s) }

// add adds the definition λbinders. val of type Πbinders. ty.
func (d *deriver) add(n kernel.Name, binders []*kernel.Expr, ty, val *kernel.Expr) {
	if err := d.c.addDefinition(n, d.rps, kernel.PiOver(binders, ty), kernel.LamOver(binders, val)); err != nil {
		panic(err)
	}
	d.added = append(d.added, n)
}

// derived returns the derived constant s of type k, at universe u.
func (d *deriver) derived(k int, s string, u *kernel.Level) *kernel.Expr {
	return kernel.Const(d.name(k, s), append([]*kernel.Level{u}, d.tls...)...)
}

// rec returns the eliminator of type k, at universe u.
func (d *deriver) rec(k int, u *kernel.Level) *kernel.Expr {
	if !d.large {
		return kernel.Const(d.name(k, "Rec"), d.tls...)
	}
	return d.derived(k, "Rec", u)
}

func (d *deriver) typeApp(k int, args ...*kernel.Expr) *kernel.Expr {
	return kernel.App(kernel.Const(d.group[k], d.tls...), cat(d.params, args)...)
}

func prelude(n string, ls ...*kernel.Level) *kernel.Expr {
	return kernel.Const(kernel.MkName(preludePath, splitName(n)...), ls...)
}

func (d *deriver) typeOf(e *kernel.Expr) *kernel.Expr {
	t, err := d.tc.Infer(e)
	if err != nil {
		panic(err)
	}
	return t
}

// sortOf returns the universe of the type t.
func (d *deriver) sortOf(t *kernel.Expr) *kernel.Level {
	s, err := d.tc.WHNF(d.typeOf(t))
	if err != nil {
		panic(err)
	}
	if s.Kind() != kernel.KSort {
		panic(fmt.Errorf("not a type"))
	}
	return s.SortLevel()
}

// motives returns, for each type j, λ(indices, t). f(j, indices, t).
func (d *deriver) motives(f func(j int, ys []*kernel.Expr) *kernel.Expr) []*kernel.Expr {
	var ms []*kernel.Expr
	for j := range d.group {
		ys, _ := open(d.motive[j].Type(), -1)
		ms = append(ms, kernel.LamOver(ys, f(j, ys)))
	}
	return ms
}

// canon is the opening of a minor premise: its fields, induction
// hypotheses, result indices, and constructor application.
type canon struct {
	fields, ihs, indices []*kernel.Expr
	ctorApp              *kernel.Expr
}

// minor opens minor premise i afresh, with the motives replaced by ms if
// ms is not nil.
func (d *deriver) minor(i int, ms []*kernel.Expr) (fields, ihs, indices []*kernel.Expr, ctorApp *kernel.Expr) {
	cn := d.canon[i]
	fields = fresh(cn.fields, kernel.BDefault)
	for _, h := range cn.ihs {
		t := replace(h.Type(), cn.fields, fields)
		if ms != nil {
			t = replace(t, d.motive, ms)
		}
		ihs = append(ihs, kernel.NewLocal(h.Name(), kernel.BDefault, t))
	}
	indices = replaceAll(cn.indices, cn.fields, fields)
	ctorApp = replace(cn.ctorApp, cn.fields, fields)
	return
}

func replaceAll(ts, xs, vs []*kernel.Expr) []*kernel.Expr {
	out := make([]*kernel.Expr, len(ts))
	for i, t := range ts {
		out[i] = replace(t, xs, vs)
	}
	return out
}

// casesOn: Π [params] [motive] [indices] (t) (minors of T_k). motive(indices, t).
func (d *deriver) casesOn(k int) {
	m := d.motive[k]
	ms := d.motives(func(j int, ys []*kernel.Expr) *kernel.Expr {
		if j == k {
			return kernel.App(m, ys...)
		}
		return prelude("PUnit", d.elim)
	})
	var own, minors []*kernel.Expr
	for i := range d.minors {
		fields, ihs, indices, ctorApp := d.minor(i, ms)
		body := prelude("PUnit.Mk", d.elim)
		if d.minorK[i] == k {
			x := kernel.NewLocal(d.minors[i].Name(), kernel.BDefault,
				kernel.PiOver(fields, kernel.App(m, cat(indices, []*kernel.Expr{ctorApp})...)))
			own = append(own, x)
			body = kernel.App(x, fields...)
		}
		minors = append(minors, kernel.LamOver(cat(fields, ihs), body))
	}
	t := d.major[k]
	val := kernel.App(d.rec(k, d.elim), cat(d.params, ms, minors, d.idx[k], []*kernel.Expr{t})...)
	ty := kernel.App(m, cat(d.idx[k], []*kernel.Expr{t})...)
	binders := cat(d.params, []*kernel.Expr{m}, d.idx[k], []*kernel.Expr{t}, own)
	bs := slices.Clone(binders)
	bs[len(d.params)] = kernel.NewLocal("motive", m.Info(), m.Type())
	for i := len(d.params) + 1; i < len(bs); i++ {
		bs[i] = kernel.NewLocal(bs[i].Name(), bs[i].Info(), replace(bs[i].Type(), binders[:i], bs[:i]))
	}
	d.add(d.name(k, "CasesOn"), bs, replace(ty, binders, bs), replace(val, binders, bs))
}

// rlevel is the universe of Below: max(1, u), and at least the types'
// universe for reflexive types, whose recursive fields are functions.
func (d *deriver) rlevel() *kernel.Level {
	l := kernel.LMax(kernel.LNum(1), d.elim)
	for i := range d.minors {
		_, ihs, _, _ := d.minor(i, nil)
		for _, h := range ihs {
			if h.Type().Kind() == kernel.KPi {
				return kernel.LMax(l, d.level)
			}
		}
	}
	return l
}

// below: Π [params] [motives] [indices] (t). Sort(max(1, u)): the motive
// at each recursive field of t, paired with that field's Below, nested
// in pairs that end with PUnit.
func (d *deriver) below(k int) {
	rl := d.rlevel()
	ms := d.motives(func(int, []*kernel.Expr) *kernel.Expr { return kernel.Sort(rl) })
	var minors []*kernel.Expr
	for i := range d.minors {
		fields, ihs, _, _ := d.minor(i, ms)
		cn := d.canon[i]
		r := prelude("PUnit", rl)
		for j := len(ihs) - 1; j >= 0; j-- {
			zs, body := open(replace(cn.ihs[j].Type(), cn.fields, fields), -1)
			elem := kernel.PiOver(zs, d.pprod(body, kernel.App(ihs[j], zs...)))
			r = d.pprod(elem, r)
		}
		minors = append(minors, kernel.LamOver(cat(fields, ihs), r))
	}
	t := d.major[k]
	val := kernel.App(d.rec(k, kernel.LSucc(rl)), cat(d.params, ms, minors, d.idx[k], []*kernel.Expr{t})...)
	d.add(d.name(k, "Below"), cat(d.params, d.motive, d.idx[k], []*kernel.Expr{t}), kernel.Sort(rl), val)
}

// pprod returns PProd(a, b).
func (d *deriver) pprod(a, b *kernel.Expr) *kernel.Expr {
	return kernel.App(prelude("PProd", d.sortOf(a), d.sortOf(b)), a, b)
}

// pmk returns PProd.Mk(x, y).
func (d *deriver) pmk(x, y *kernel.Expr) *kernel.Expr {
	a, b := d.typeOf(x), d.typeOf(y)
	return kernel.App(prelude("PProd.Mk", d.sortOf(a), d.sortOf(b)), a, b, x, y)
}

// brecOn: Π [params] [motives] [indices] (t) (F_j)... motive_k(indices, t),
// where F_j : Π [indices] (t) (f Below_j(t)). motive_j(indices, t).
func (d *deriver) brecOn(k int) {
	rl := d.rlevel()
	belowOf := func(j int, args []*kernel.Expr) *kernel.Expr {
		return kernel.App(d.derived(j, "Below", d.elim), cat(d.params, d.motive, args)...)
	}
	var fs []*kernel.Expr
	for j := range d.group {
		ys := fresh(cat(d.idx[j], []*kernel.Expr{d.major[j]}), kernel.BImplicit)
		ys[len(ys)-1] = kernel.NewLocal("t", kernel.BDefault, ys[len(ys)-1].Type())
		f := kernel.NewLocal("f", kernel.BDefault, belowOf(j, ys))
		name := "F"
		if len(d.group) > 1 {
			name = fmt.Sprintf("F_%d", j+1)
		}
		fs = append(fs, kernel.NewLocal(name, kernel.BDefault, kernel.PiOver(append(ys, f), kernel.App(d.motive[j], ys...))))
	}
	ms := d.motives(func(j int, ys []*kernel.Expr) *kernel.Expr {
		return d.pprod(kernel.App(d.motive[j], ys...), belowOf(j, ys))
	})
	var minors []*kernel.Expr
	for i := range d.minors {
		fields, ihs, indices, ctorApp := d.minor(i, ms)
		b := prelude("PUnit.Mk", rl)
		for j := len(ihs) - 1; j >= 0; j-- {
			b = d.pmk(ihs[j], b)
		}
		j := d.minorK[i]
		args := cat(indices, []*kernel.Expr{ctorApp})
		r := d.pmk(kernel.App(fs[j], append(args, b)...), b)
		minors = append(minors, kernel.LamOver(cat(fields, ihs), r))
	}
	t := d.major[k]
	rec := kernel.App(d.rec(k, rl), cat(d.params, ms, minors, d.idx[k], []*kernel.Expr{t})...)
	val := kernel.Proj(kernel.MkName(preludePath, "PProd"), 0, rec)
	ty := kernel.App(d.motive[k], cat(d.idx[k], []*kernel.Expr{t})...)
	d.add(d.name(k, "BRecOn"), cat(d.params, d.motive, d.idx[k], []*kernel.Expr{t}, fs), ty, val)
}

// eqs returns the equations between the fields xs and ys of minor
// premise i, as locals: HEq for a field whose type depends on earlier
// fields, Eq otherwise. Proofs are skipped.
func (d *deriver) eqs(i int, xs, ys []*kernel.Expr) []*kernel.Expr {
	cn := d.canon[i]
	var hs []*kernel.Expr
	for j := range xs {
		a, b := xs[j].Type(), ys[j].Type()
		l := d.sortOf(a)
		if kernel.LevelEquiv(l, kernel.LZero()) {
			continue
		}
		var eq *kernel.Expr
		if kernel.Abstract(cn.fields[j].Type(), cn.fields[:j]...).HasLooseBVars() {
			eq = kernel.App(prelude("HEq", l), a, xs[j], b, ys[j])
		} else {
			eq = kernel.App(prelude("Eq", l), a, xs[j], ys[j])
		}
		hs = append(hs, kernel.NewLocal("h_"+xs[j].Name(), kernel.BDefault, eq))
	}
	return hs
}

// refls proves the equations eqs(i, xs, xs).
func (d *deriver) refls(i int, xs []*kernel.Expr) []*kernel.Expr {
	var ps []*kernel.Expr
	for _, h := range d.eqs(i, xs, xs) {
		f, args := kernel.AppArgs(h.Type())
		refl := prelude(f.ConstName().Last()+".Refl", f.Levels()...)
		ps = append(ps, kernel.App(refl, args[0], args[1]))
	}
	return ps
}

// open2 opens the indices and major premise of type k afresh.
func (d *deriver) open2(k int) ([]*kernel.Expr, *kernel.Expr) {
	ys := fresh(cat(d.idx[k], []*kernel.Expr{d.major[k]}), kernel.BDefault)
	return ys[:len(ys)-1], ys[len(ys)-1]
}

// noConfusionType: Π [params] [indices] (P Sort(u)) (v1 v2). Sort(u). For
// the same constructor it is (equal fields → P) → P, and otherwise P.
func (d *deriver) noConfusionType(k int) {
	u := d.elim
	P := kernel.NewLocal("P", kernel.BDefault, kernel.Sort(u))
	v1 := kernel.NewLocal("v1", kernel.BDefault, d.major[k].Type())
	v2 := kernel.NewLocal("v2", kernel.BDefault, d.major[k].Type())
	var minors []*kernel.Expr
	for i := range d.minors {
		if d.minorK[i] != k {
			continue
		}
		xs, _, indices, _ := d.minor(i, nil)
		w := kernel.NewLocal("v2", kernel.BDefault, d.typeApp(k, indices...))
		var inner []*kernel.Expr
		for i2 := range d.minors {
			if d.minorK[i2] != k {
				continue
			}
			zs, _, _, _ := d.minor(i2, nil)
			r := P
			if i2 == i {
				h := kernel.NewLocal("k", kernel.BDefault, kernel.PiOver(d.eqs(i, xs, zs), P))
				r = kernel.PiOver([]*kernel.Expr{h}, P)
			}
			inner = append(inner, kernel.LamOver(zs, r))
		}
		is, t := d.open2(k)
		motive := kernel.LamOver(append(is, t), kernel.Sort(u))
		in := kernel.App(d.derived(k, "CasesOn", kernel.LSucc(u)), cat(d.params, []*kernel.Expr{motive}, indices, []*kernel.Expr{w}, inner)...)
		minors = append(minors, kernel.LamOver(append(xs, w), in))
	}
	is, t := d.open2(k)
	x := kernel.NewLocal("v2", kernel.BDefault, t.Type())
	motive := kernel.LamOver(append(is, t), kernel.PiOver([]*kernel.Expr{x}, kernel.Sort(u)))
	cases := d.derived(k, "CasesOn", kernel.LMax(d.level, kernel.LSucc(u)))
	val := kernel.App(kernel.App(cases, cat(d.params, []*kernel.Expr{motive}, d.idx[k], []*kernel.Expr{v1}, minors)...), v2)
	d.add(d.name(k, "NoConfusionType"), cat(d.params, d.idx[k], []*kernel.Expr{P, v1, v2}), kernel.Sort(u), val)
}

// noConfusion: Π [params] [indices] [P Sort(u)] [v1 v2] (h v1 == v2).
// NoConfusionType(P, v1, v2).
func (d *deriver) noConfusion(k int) {
	u := d.elim
	P := kernel.NewLocal("P", kernel.BImplicit, kernel.Sort(u))
	T := d.major[k].Type()
	v1 := kernel.NewLocal("v1", kernel.BImplicit, T)
	v2 := kernel.NewLocal("v2", kernel.BImplicit, T)
	nct := func(idx []*kernel.Expr, a, b *kernel.Expr) *kernel.Expr {
		return kernel.App(d.derived(k, "NoConfusionType", u), cat(d.params, idx, []*kernel.Expr{P, a, b})...)
	}
	eq := func(a, b *kernel.Expr) *kernel.Expr { return kernel.App(prelude("Eq", d.level), T, a, b) }
	h := kernel.NewLocal("h", kernel.BDefault, eq(v1, v2))

	// The diagonal NoConfusionType(P, v1, v1), by cases on v1.
	is, t := d.open2(k)
	cmotive := kernel.LamOver(append(is, t), nct(is, t, t))
	var minors []*kernel.Expr
	for i := range d.minors {
		if d.minorK[i] != k {
			continue
		}
		xs, _, _, _ := d.minor(i, nil)
		f := kernel.NewLocal("k", kernel.BDefault, kernel.PiOver(d.eqs(i, xs, xs), P))
		minors = append(minors, kernel.LamOver(append(xs, f), kernel.App(f, d.refls(i, xs)...)))
	}
	diag := kernel.App(d.derived(k, "CasesOn", u), cat(d.params, []*kernel.Expr{cmotive}, d.idx[k], []*kernel.Expr{v1}, minors)...)

	b := kernel.NewLocal("b", kernel.BDefault, T)
	hb := kernel.NewLocal("h", kernel.BDefault, eq(v1, b))
	emotive := kernel.LamOver([]*kernel.Expr{b, hb}, nct(d.idx[k], v1, b))
	val := kernel.App(prelude("Eq.Rec", u, d.level), T, v1, emotive, diag, v2, h)
	ty := nct(d.idx[k], v1, v2)
	d.add(d.name(k, "NoConfusion"), cat(d.params, d.idx[k], []*kernel.Expr{P, v1, v2, h}), ty, val)
}
