package elab

import (
	"fmt"
	"slices"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// Structural recursion (spec §6.9), compiled through T.BRecOn as Lean 4
// does. Each member of a recursive part recurses on one of its
// parameters, x, of an inductive type T of one group. The leading
// parameters that every call passes unchanged are fixed; the indices of
// x's type and the other parameters vary. For each type of the group,
// the motive gives the results of the members that recurse on it:
//
//	motive_T(is, x) = Π(others). result
//
// tupled with PProd when several members share the group. The body of a
// member becomes the function F of BRecOn, which receives the results on
// the values smaller than x in T.Below. Each T.CasesOn on x, or on a
// value smaller than x, also receives its Below, so that the cases find
// the results for the constructor's recursive fields there. A recursive
// call on such a field becomes a projection.

// recOcc is a use of a member of a recursive group: a call, normally.
type recOcc struct {
	obj *Object
	pos syntax.Pos
}

// recMember is a member of a recursive part, opened.
type recMember struct {
	*member
	bs   []*kernel.Expr // its variables and parameters, as locals
	body *kernel.Expr
	res  *kernel.Expr // its result type

	k      int            // the position of x among bs
	is     []*kernel.Expr // the indices of x's type: locals among bs
	others []*kernel.Expr // the other varying parameters
	typ    int            // the index of x's type in the inductive group
}

// termination is a failed attempt to show termination.
type termination struct {
	pos syntax.Pos
	msg string
}

// compileRecursion compiles a recursive part of a group by structural
// recursion, and adds it.
func (c *checker) compileRecursion(ms []*member) bool {
	var rs []*recMember
	for _, m := range ms {
		bs, res := open(m.ty, len(m.binders))
		body := m.val
		for range bs {
			body = body.Body()
		}
		body = kernel.Instantiate(body, bs...)
		rs = append(rs, &recMember{member: m, bs: bs, body: body, res: res})
	}
	fixed := c.fixedPrefix(rs)
	cands := make([][]int, len(rs))
	for i, r := range rs {
		for k := fixed; k < len(r.bs); k++ {
			if c.candidate(r, k, rs[0].bs[:fixed]) {
				cands[i] = append(cands[i], k)
			}
		}
		if len(cands[i]) == 0 {
			for k := range fixed {
				if c.candidate(r, k, nil) {
					c.errorf(c.firstCall(r), "cannot prove termination of %s: this call passes %s unchanged", r.di.obj.Name, r.bs[k].Name())
					return false
				}
			}
			c.errorf(c.firstCall(r), "cannot prove termination of %s: no parameter is of an inductive type", r.di.obj.Name)
			return false
		}
	}
	var first *termination
	tried := 0
	choice := make([]int, len(rs))
	var try func(i int) bool
	try = func(i int) bool {
		if i < len(rs) {
			for _, k := range cands[i] {
				choice[i] = k
				if try(i + 1) {
					return true
				}
				if tried >= maxRecursionAttempts {
					return false
				}
			}
			return false
		}
		tried++
		ok, fail := c.structural(rs, fixed, choice)
		if !ok && first == nil {
			first = fail
		}
		return ok
	}
	if try(0) {
		return true
	}
	if first != nil {
		var names []string
		for _, r := range rs {
			for _, k := range cands[slices.Index(rs, r)] {
				names = append(names, r.bs[k].Name())
			}
		}
		c.errorf(first.pos, "%s (tried %s)", first.msg, strings.Join(names, ", "))
	}
	return false
}

const maxRecursionAttempts = 64

// firstCall returns the position of the first recursive call in r.
func (c *checker) firstCall(r *recMember) syntax.Pos {
	pos := r.di.obj.Pos
	forEachExpr(r.body, func(x *kernel.Expr) bool {
		if o, ok := c.recOccs[x.ID()]; ok && x.Kind() == kernel.KFVar && pos == r.di.obj.Pos {
			pos = o.pos
		}
		return x.HasFVar()
	})
	return pos
}

// fixedPrefix returns the number of leading parameters that every call
// passes unchanged, the caller's own, and that all members share. The
// other members then use the first one's locals for them.
func (c *checker) fixedPrefix(rs []*recMember) int {
	n := len(rs[0].bs)
	for _, r := range rs {
		n = min(n, len(r.bs))
		t := r.ty
		for p := 0; p < n; p++ {
			if !kernel.Equal(t.Type(), rs[0].bs[p].Type()) {
				n = p
				break
			}
			t = kernel.Instantiate(t.Body(), rs[0].bs[p])
		}
	}
	for _, r := range rs {
		forEachApp(r.body, func(f *kernel.Expr, args []*kernel.Expr) {
			if _, ok := c.recOccs[f.ID()]; !ok || f.Kind() != kernel.KFVar {
				return
			}
			p := 0
			for p < n && p < len(args) && args[p] == r.bs[p] {
				p++
			}
			n = p
		})
	}
	for _, r := range rs[1:] {
		rest, res := open(instantiatePis(r.ty, rs[0].bs[:n]), len(r.bs)-n)
		r.bs = append(slices.Clone(rs[0].bs[:n]), rest...)
		r.res = res
		body := r.val
		for range r.bs {
			body = body.Body()
		}
		r.body = kernel.Instantiate(body, r.bs...)
	}
	return n
}

// forEachApp calls f on each maximal application in t, with its head and
// arguments, and on each free variable not at the head of one, without
// arguments.
func forEachApp(t *kernel.Expr, f func(head *kernel.Expr, args []*kernel.Expr)) {
	if !t.HasFVar() {
		return
	}
	switch t.Kind() {
	case kernel.KApp:
		h, args := kernel.AppArgs(t)
		if h.Kind() == kernel.KFVar {
			f(h, args)
		} else {
			forEachApp(h, f)
		}
		for _, a := range args {
			forEachApp(a, f)
		}
	case kernel.KFVar:
		f(t, nil)
	case kernel.KLam, kernel.KPi:
		forEachApp(t.Type(), f)
		forEachApp(t.Body(), f)
	case kernel.KLet:
		forEachApp(t.Type(), f)
		forEachApp(t.Value(), f)
		forEachApp(t.Body(), f)
	case kernel.KProj:
		forEachApp(t.Arg(), f)
	}
}

// candidate reports whether parameter k of r can be the one it recurses
// on: of an inductive type that eliminates into any universe, whose
// parameters are fixed and whose indices are distinct other parameters.
func (c *checker) candidate(r *recMember, k int, fixed []*kernel.Expr) bool {
	e := r.e
	ii, _, args, ok := e.inductiveOf(r.di.obj.Pos, r.bs[k].Type())
	if !ok {
		return false
	}
	if _, ok := c.env.Lookup(ii.All[0].Append("BRecOn")); !ok {
		return false
	}
	allowed := map[uint64]bool{}
	for _, x := range fixed {
		allowed[x.ID()] = true
	}
	varying := map[uint64]bool{}
	for _, x := range r.bs[len(fixed):] {
		varying[x.ID()] = true
	}
	for _, p := range args[:ii.NumParams] {
		if mentionsAny(p, varying) {
			return false
		}
	}
	seen := map[uint64]bool{}
	for _, i := range args[ii.NumParams:] {
		if i.Kind() != kernel.KFVar || !varying[i.ID()] || seen[i.ID()] || i == r.bs[k] {
			return false
		}
		seen[i.ID()] = true
	}
	return true
}

// structural tries to compile rs by structural recursion on the
// parameters at positions ks. On success it adds the members.
func (c *checker) structural(rs []*recMember, fixed int, ks []int) (ok bool, fail *termination) {
	e := rs[0].e
	var group []kernel.Name
	var tf *kernel.Expr
	var params []*kernel.Expr
	for i, r := range rs {
		r.k = ks[i]
		x := r.bs[r.k]
		ii, f, args, _ := e.inductiveOf(r.di.obj.Pos, x.Type())
		if i == 0 {
			group, tf, params = ii.All, f, args[:ii.NumParams]
		} else if !slices.Equal(ii.All, group) || !slices.EqualFunc(f.Levels(), tf.Levels(), kernel.LevelEquiv) ||
			!slices.EqualFunc(args[:ii.NumParams], params, kernel.Equal) {
			return false, &termination{c.firstCall(r), fmt.Sprintf("cannot prove termination of %s: the members of the group recurse on unrelated types", r.di.obj.Name)}
		}
		r.typ = slices.Index(group, f.ConstName())
		r.is = args[ii.NumParams:]
		r.others = nil
		for j, b := range r.bs[fixed:] {
			if j+fixed != r.k && !slices.Contains(r.is, b) {
				r.others = append(r.others, b)
			}
		}
	}
	s := &structural{c: c, e: e, rs: rs, group: group, tf: tf, params: params}
	defer func() {
		if r := recover(); r != nil {
			t, isFail := r.(*termination)
			if !isFail {
				panic(r)
			}
			ok, fail = false, t
		}
	}()
	return s.build(), nil
}

// structural builds one attempt.
type structural struct {
	c      *checker
	e      *elab
	rs     []*recMember
	group  []kernel.Name
	tf     *kernel.Expr // the head of the types, with their levels
	params []*kernel.Expr
	single bool
	u      *kernel.Level    // the universe of the motives
	motive []*kernel.Expr   // one per type of the group
	byType [][]*recMember   // the members that recurse on each type
	slot   map[*Object]int  // a member's place in its type's tuple
	member map[*Object]*recMember

}

func (s *structural) fail(pos syntax.Pos, format string, args ...any) {
	panic(&termination{pos, fmt.Sprintf(format, args...)})
}

func (s *structural) levels(u *kernel.Level) []*kernel.Level {
	return append([]*kernel.Level{u}, s.tf.Levels()...)
}

// result returns Π(others). res of member r, at the indices is and the
// value x, with fresh locals for the others.
func (s *structural) result(r *recMember, is []*kernel.Expr, x *kernel.Expr) (*kernel.Expr, []*kernel.Expr) {
	from := append(slices.Clone(r.is), r.bs[r.k])
	to := append(slices.Clone(is), x)
	var others []*kernel.Expr
	for _, o := range r.others {
		n := kernel.NewLocal(o.Name(), o.Info(), replace(o.Type(), from, to))
		others = append(others, n)
		from, to = append(from, o), append(to, n)
	}
	return kernel.PiOver(others, replace(r.res, from, to)), others
}

func (s *structural) sortOf(t *kernel.Expr) *kernel.Level {
	return s.e.sortLevel(&syntax.Name{}, t, s.e.inferType(syntax.NoPos, t))
}

func (s *structural) build() bool {
	c := s.c
	s.single = len(s.rs) == 1
	s.byType = make([][]*recMember, len(s.group))
	s.slot, s.member = map[*Object]int{}, map[*Object]*recMember{}
	for _, r := range s.rs {
		s.slot[r.di.obj] = len(s.byType[r.typ])
		s.byType[r.typ] = append(s.byType[r.typ], r)
		s.member[r.di.obj] = r
	}
	// The universe of the motives.
	var levels []*kernel.Level
	for _, r := range s.rs {
		t, _ := s.result(r, r.is, r.bs[r.k])
		levels = append(levels, s.sortOf(t))
	}
	if s.single {
		s.u = levels[0]
	} else {
		s.u = kernel.LNum(1)
		for _, l := range levels {
			s.u = kernel.LMax(s.u, l)
		}
		s.u = kernel.NormalizeLevel(s.u)
	}
	// The motives.
	for j := range s.group {
		is, x := s.openType(j)
		var body *kernel.Expr
		if s.single {
			if j == s.rs[0].typ {
				body, _ = s.result(s.rs[0], is, x)
			} else {
				body = prelude("PUnit", s.u)
			}
		} else {
			body = prelude("PUnit", s.u)
			for k := len(s.byType[j]) - 1; k >= 0; k-- {
				rt, _ := s.result(s.byType[j][k], is, x)
				body = s.pprod(rt, body)
			}
		}
		s.motive = append(s.motive, kernel.LamOver(append(is, x), body))
	}
	// The functions F of BRecOn, one per type.
	var fs []*kernel.Expr
	for j := range s.group {
		is, x := s.openType(j)
		b := kernel.NewLocal("below", kernel.BDefault, s.below(j, is, x))
		var body *kernel.Expr
		if s.single {
			if j == s.rs[0].typ {
				body = s.function(s.rs[0], is, x, b)
			} else {
				body = prelude("PUnit.Mk", s.u)
			}
		} else {
			body = prelude("PUnit.Mk", s.u)
			for k := len(s.byType[j]) - 1; k >= 0; k-- {
				body = s.pmk(s.function(s.byType[j][k], is, x, b), body)
			}
		}
		fs = append(fs, kernel.LamOver(append(append(is, x), b), body))
	}
	// The members.
	for _, r := range s.rs {
		x := r.bs[r.k]
		brec := kernel.App(kernel.Const(s.group[r.typ].Append("BRecOn"), s.levels(s.u)...),
			append(append(append(slices.Clone(s.params), s.motive...), append(slices.Clone(r.is), x)...), fs...)...)
		val := kernel.LamOver(r.bs, kernel.App(s.component(brec, r), r.others...))
		ty := kernel.PiOver(r.bs, r.res)
		pos := r.di.obj.Pos
		if !r.e.protect(func() {
			r.e.closed(pos, ty, val)
			if r.thm {
				r.e.add(pos, c.env.AddTheorem(r.di.obj.KName, r.lps, ty, val))
			} else {
				r.e.add(pos, c.env.AddDefinition(r.di.obj.KName, r.lps, ty, val))
			}
		}) {
			return false
		}
	}
	return true
}

// openType returns fresh locals for the indices and a value of type j,
// named after the parameter of the first member that recurses on it.
func (s *structural) openType(j int) ([]*kernel.Expr, *kernel.Expr) {
	t := kernel.Const(s.group[j], s.tf.Levels()...)
	ty := instantiatePis(s.e.typeOfConst(t), s.params)
	is, _ := open(ty, -1)
	name := "x"
	if len(s.byType[j]) > 0 {
		r := s.byType[j][0]
		name = r.bs[r.k].Name()
		if len(r.is) == len(is) {
			out := make([]*kernel.Expr, len(is))
			for k := range is {
				out[k] = kernel.NewLocal(r.is[k].Name(), is[k].Info(), replace(is[k].Type(), is[:k], out[:k]))
			}
			is = out
		}
	}
	x := kernel.NewLocal(name, kernel.BDefault, kernel.App(t, append(slices.Clone(s.params), is...)...))
	return is, x
}

// below returns T_j.Below(is, x).
func (s *structural) below(j int, is []*kernel.Expr, x *kernel.Expr) *kernel.Expr {
	f := kernel.Const(s.group[j].Append("Below"), s.levels(s.u)...)
	return kernel.App(f, append(append(append(slices.Clone(s.params), s.motive...), is...), x)...)
}

func (s *structural) pprod(a, b *kernel.Expr) *kernel.Expr {
	return kernel.App(prelude("PProd", s.sortOf(a), s.sortOf(b)), a, b)
}

func (s *structural) pmk(x, y *kernel.Expr) *kernel.Expr {
	a, b := s.e.inferType(syntax.NoPos, x), s.e.inferType(syntax.NoPos, y)
	return kernel.App(prelude("PProd.Mk", s.sortOf(a), s.sortOf(b)), a, b, x, y)
}

// component returns member r's part of v, a value of its type's motive.
func (s *structural) component(v *kernel.Expr, r *recMember) *kernel.Expr {
	if s.single {
		return v
	}
	pprod := kernel.MkName(preludePath, "PProd")
	for range s.slot[r.di.obj] {
		v = kernel.Proj(pprod, 1, v)
	}
	return kernel.Proj(pprod, 0, v)
}

// function returns λ(others). body of member r, at the indices is and the
// value x, with the recursive calls replaced, given b : Below(is, x).
func (s *structural) function(r *recMember, is []*kernel.Expr, x, b *kernel.Expr) *kernel.Expr {
	_, others := s.result(r, is, x)
	from := append(append(slices.Clone(r.is), r.bs[r.k]), r.others...)
	to := append(append(slices.Clone(is), x), others...)
	return kernel.LamOver(others, s.rewrite(replace(r.body, from, to), []*kernel.Expr{b}))
}

// rewrite replaces the recursive calls in t, given the locals belows,
// each of type Below(…) of a value. It passes them on to the
// eliminations of the values they mention.
func (s *structural) rewrite(t *kernel.Expr, belows []*kernel.Expr) *kernel.Expr {
	if !t.HasFVar() {
		return t
	}
	switch t.Kind() {
	case kernel.KFVar:
		if o, ok := s.c.recOccs[t.ID()]; ok {
			s.fail(o.pos, "cannot prove termination of %s: it is used here without its arguments", o.obj.Name)
		}
		return t
	case kernel.KApp:
		f, args := kernel.AppArgs(t)
		if f.Kind() == kernel.KFVar {
			if o, ok := s.c.recOccs[f.ID()]; ok {
				return s.call(o, args, belows)
			}
		}
		if r := s.cases(f, args, belows); r != nil {
			return r
		}
		f = s.rewrite(f, belows)
		out := make([]*kernel.Expr, len(args))
		for i, a := range args {
			out[i] = s.rewrite(a, belows)
		}
		return kernel.App(f, out...)
	case kernel.KLam, kernel.KPi:
		x := kernel.NewLocal(t.Name(), t.Info(), s.rewrite(t.Type(), belows))
		body := s.rewrite(kernel.Instantiate(t.Body(), x), belows)
		if t.Kind() == kernel.KLam {
			return kernel.LamOver([]*kernel.Expr{x}, body)
		}
		return kernel.PiOver([]*kernel.Expr{x}, body)
	case kernel.KLet:
		x := kernel.NewLetFVar(t.Name(), s.rewrite(t.Type(), belows), s.rewrite(t.Value(), belows))
		return kernel.LamOver([]*kernel.Expr{x}, s.rewrite(kernel.Instantiate(t.Body(), x), belows))
	case kernel.KProj:
		return kernel.Proj(t.ConstName(), t.Index(), s.rewrite(t.Arg(), belows))
	}
	return t
}

// call replaces a recursive call: its argument in x's place must be a
// value smaller than x, whose result one of belows holds.
func (s *structural) call(o recOcc, args, belows []*kernel.Expr) *kernel.Expr {
	r := s.member[o.obj]
	if r == nil || len(args) < len(r.bs) {
		s.fail(o.pos, "cannot prove termination of %s: this call does not give all its arguments", o.obj.Name)
	}
	y := args[r.k]
	var res *kernel.Expr
	for i := len(belows) - 1; i >= 0 && res == nil; i-- {
		res = s.find(belows[i], belows[i].Type(), r.typ, y)
	}
	if res == nil {
		s.fail(o.pos, "cannot prove termination of %s: in this call, %s is not structurally smaller than %s",
			o.obj.Name, s.e.str(s.e.instantiate(y)), r.bs[r.k].Name())
	}
	var rest []*kernel.Expr
	for j, b := range r.bs {
		if slices.Contains(r.others, b) {
			rest = append(rest, s.rewrite(args[j], belows))
		}
	}
	for _, a := range args[len(r.bs):] {
		rest = append(rest, s.rewrite(a, belows))
	}
	return kernel.App(s.component(res, r), rest...)
}

// find looks in b, of type ty, a Below, for the result at the value y of
// type j. Below(t) reduces to the results for the recursive fields of t,
// each paired with their own Below, in nested PProds that end with
// PUnit.
func (s *structural) find(b, ty *kernel.Expr, j int, y *kernel.Expr) *kernel.Expr {
	e := s.e
	pprod := kernel.MkName(preludePath, "PProd")
	for {
		t := e.whnf(syntax.NoPos, ty)
		f, args := kernel.AppArgs(t)
		if f.Kind() != kernel.KConst || f.ConstName() != pprod || len(args) != 2 {
			return nil
		}
		// args[0] is PProd(motive(…, v), Below(v)), or a function to
		// such pairs for a reflexive field.
		g, pair := kernel.AppArgs(args[0])
		if g.Kind() == kernel.KConst && g.ConstName() == pprod && len(pair) == 2 {
			m, margs := kernel.AppArgs(pair[0])
			if k := slices.IndexFunc(s.motive, func(x *kernel.Expr) bool { return kernel.Equal(x, m) }); k >= 0 && len(margs) > 0 {
				elem := kernel.Proj(pprod, 0, b)
				if v := margs[len(margs)-1]; k == j && e.isDefEq(syntax.NoPos, v, y) {
					return kernel.Proj(pprod, 0, elem)
				}
				if r := s.find(kernel.Proj(pprod, 1, elem), pair[1], j, y); r != nil {
					return r
				}
			}
		}
		b, ty = kernel.Proj(pprod, 1, b), args[1]
	}
}

// cases rewrites T.CasesOn(params, motive, indices, z, minors…)(extra…)
// where z is a local that some of belows mention, and T is a type of the
// group: the motive generalizes those belows too, so that each case sees
// them at its constructor, where they reduce to the results for its
// recursive fields. It returns nil for other terms.
func (s *structural) cases(f *kernel.Expr, args, belows []*kernel.Expr) *kernel.Expr {
	if f.Kind() != kernel.KConst || f.ConstName().Last() != "CasesOn" {
		return nil
	}
	tname := f.ConstName().Prefix()
	j := slices.Index(s.group, tname)
	if j < 0 {
		return nil
	}
	d, _ := s.c.env.Lookup(tname)
	ii, _ := d.Inductive()
	np, ni, nc := ii.NumParams, ii.NumIndices, len(ii.Ctors)
	if len(args) < np+2+ni+nc {
		return nil
	}
	z := args[np+1+ni]
	idx := args[np+1 : np+1+ni]
	if z.Kind() != kernel.KFVar || z.Value() != nil {
		return nil
	}
	from := []*kernel.Expr{z}
	for _, i := range idx {
		if i.Kind() != kernel.KFVar || i.Value() != nil || slices.Contains(from, i) {
			return nil
		}
		from = append(from, i)
	}
	ids := map[uint64]bool{}
	for _, x := range from {
		ids[x.ID()] = true
	}
	var gens, kept []*kernel.Expr
	for _, b := range belows {
		if mentionsAny(b.Type(), ids) {
			gens = append(gens, b)
		} else {
			kept = append(kept, b)
		}
	}
	if len(gens) == 0 {
		return nil
	}
	at := func(is []*kernel.Expr, v *kernel.Expr) []*kernel.Expr {
		var out []*kernel.Expr
		for _, g := range gens {
			out = append(out, kernel.NewLocal(g.Name(), kernel.BDefault, replace(g.Type(), from, append([]*kernel.Expr{v}, is...))))
		}
		return out
	}
	is, y := s.openType(j)
	gy := at(is, y)
	nbody := kernel.PiOver(gy, headBeta(args[np], append(slices.Clone(is), y)))
	level := s.sortOf(nbody)
	nmotive := kernel.LamOver(append(is, y), nbody)
	ls := f.Levels()
	nf := kernel.Const(f.ConstName(), append([]*kernel.Level{level}, ls[1:]...)...)
	tls := ls[1:]
	params := args[:np]

	var minors []*kernel.Expr
	for ci, c := range ii.Ctors {
		ct := instantiatePis(s.e.typeOfConst(kernel.Const(c, tls...)), params)
		fields, res := open(ct, -1)
		// Keep the names that the case gave its fields.
		minor := args[np+2+ni+ci]
		for k := range fields {
			if minor.Kind() != kernel.KLam {
				break
			}
			if n := minor.Name(); n != fields[k].Name() {
				nf := kernel.NewLocal(n, fields[k].Info(), fields[k].Type())
				for q := k + 1; q < len(fields); q++ {
					fields[q] = kernel.NewLocal(fields[q].Name(), fields[q].Info(), replace(fields[q].Type(), fields[k:k+1], []*kernel.Expr{nf}))
				}
				res = replace(res, fields[k:k+1], []*kernel.Expr{nf})
				fields[k] = nf
			}
			minor = minor.Body()
		}
		_, rargs := kernel.AppArgs(res)
		ctorApp := kernel.App(kernel.Const(c, tls...), append(slices.Clone(params), fields...)...)
		gc := at(rargs[np:], ctorApp)
		body := s.rewrite(headBeta(args[np+2+ni+ci], fields), append(slices.Clone(kept), gc...))
		minors = append(minors, kernel.LamOver(append(fields, gc...), body))
	}
	out := append(append(slices.Clone(params), nmotive), args[np+1:np+2+ni]...)
	out = append(out, minors...)
	out = append(out, gens...)
	for _, a := range args[np+2+ni+nc:] {
		out = append(out, s.rewrite(a, belows))
	}
	return kernel.App(nf, out...)
}
