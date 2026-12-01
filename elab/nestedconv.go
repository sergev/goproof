package elab

import (
	"errors"
	"slices"

	"goproof/kernel"
)

// Conversions between an auxiliary type of a nested inductive type and
// the occurrence it stands for (§6.7.2): for Tree.List, which stands for
// List[Tree[A]], Tree.List.ToList and Tree.List.OfList, and the theorems
// Tree.List.ToListOfList and Tree.List.OfListToList that they are
// inverse. They are built from the eliminators, by structural recursion.

var errNoConversion = errors.New("no conversion")

// conv builds the conversions of the auxiliary types of one group.
type conv struct {
	c      *checker
	lps    []string
	ls     []*kernel.Level
	params []*kernel.Expr // the group's parameters, implicit
	auxs   []*auxType
	occs   []*kernel.Expr // per aux, its occurrence at params
	tc     *kernel.TypeChecker
}

// conversions adds the conversions of the auxiliary types auxs, inner
// ones first. A type whose fields depend on each other, or that would
// need function extensionality, gets none.
func (c *checker) conversions(auxs []*auxType) {
	if len(auxs) == 0 {
		return
	}
	d, _ := c.env.Lookup(auxs[0].kname)
	ii, _ := d.Inductive()
	q := &conv{c: c, lps: d.LevelParams(), auxs: auxs, tc: c.env.NewTypeChecker(d.LevelParams())}
	for _, p := range q.lps {
		q.ls = append(q.ls, kernel.LParam(p))
	}
	q.params, _ = open(d.Type(), ii.NumParams)
	q.params = fresh(q.params, kernel.BImplicit)
	for _, a := range auxs {
		q.occs = append(q.occs, headBeta(a.occTerm, q.params))
	}
	done := map[int]bool{}
	for i := len(auxs) - 1; i >= 0; i-- {
		if q.aux(i, done) == nil {
			done[i] = true
		}
	}
}

func (q *conv) names(i int) (to, of, toOf, ofTo string) {
	n := q.auxs[i].occ.ind.Last()
	return "To" + n, "Of" + n, "To" + n + "Of" + n, "Of" + n + "To" + n
}

// aux adds the conversions of auxs[i], if those of the auxiliary types
// in its fields are done.
func (q *conv) aux(i int, done map[int]bool) error {
	a := q.auxs[i]
	to, of, toOf, ofTo := q.names(i)
	obj := q.c.object(a.kname)
	if obj == nil {
		return errNoConversion
	}
	for _, n := range []string{to, of, toOf, ofTo} {
		if obj.Members[n] != nil {
			return errNoConversion
		}
	}
	toT, toV, err := q.toFunc(i, done)
	if err != nil {
		return err
	}
	ofT, ofV, err := q.ofFunc(i, done)
	if err != nil {
		return err
	}
	if err := q.c.env.AddDefinition(a.kname.Append(to), q.lps, toT, toV); err != nil {
		return err
	}
	if err := q.c.env.AddDefinition(a.kname.Append(of), q.lps, ofT, ofV); err != nil {
		return err
	}
	q.member(obj, to, ObjFunc)
	q.member(obj, of, ObjFunc)
	for _, inv := range []struct {
		name   string
		toward bool
	}{{toOf, true}, {ofTo, false}} {
		ty, v, err := q.inverse(i, inv.toward, done)
		if err != nil {
			continue
		}
		if q.c.env.AddTheorem(a.kname.Append(inv.name), q.lps, ty, v) == nil {
			q.member(obj, inv.name, ObjTheorem)
		}
	}
	return nil
}

func (q *conv) member(obj *Object, name string, kind ObjKind) {
	obj.Members[name] = &Object{Kind: kind, Name: name, KName: obj.KName.Append(name), Pos: obj.Pos, Parent: obj, state: stateDone}
}

// sort returns the universe of the type t.
func (q *conv) sort(t *kernel.Expr) (*kernel.Level, error) {
	s, err := q.tc.Infer(t)
	if err == nil {
		s, err = q.tc.WHNF(s)
	}
	if err != nil {
		return nil, err
	}
	if s.Kind() != kernel.KSort {
		return nil, errNoConversion
	}
	return s.SortLevel(), nil
}

// elim applies the eliminator of the group of the type t, at the
// universe u and the type's levels ls, to params, the motives, and the
// minor premises. motive(j, is, x) is the motive of the j-th type of the
// group, or nil for PUnit; minor(ctor, fields, ihs) is the minor premise
// of a constructor, or nil for PUnit.Mk. The result takes the indices and
// the major premise.
func (q *conv) elim(t kernel.Name, u *kernel.Level, ls []*kernel.Level, params []*kernel.Expr,
	motive func(j int, is []*kernel.Expr, x *kernel.Expr) *kernel.Expr,
	minor func(ctor kernel.Name, fields, ihs []*kernel.Expr) (*kernel.Expr, error)) (*kernel.Expr, error) {
	env := q.c.env
	rn := t.Append("Rec")
	rd, ok := env.Lookup(rn)
	if !ok {
		return nil, errNoConversion
	}
	ri, _ := rd.Rec()
	d, _ := env.Lookup(t)
	ii, _ := d.Inductive()
	rls := ls
	if len(rd.LevelParams()) > len(ls) {
		rls = append([]*kernel.Level{u}, ls...)
	} else if !kernel.LevelEquiv(u, kernel.LZero()) {
		return nil, errNoConversion
	}
	ty := instantiatePis(kernel.InstantiateLevelParams(rd.Type(), rd.LevelParams(), rls), params)
	args := slices.Clone(params)
	for j := range ri.NumMotives {
		is, _ := open(ty.Type(), -1)
		x := is[len(is)-1]
		is = is[:len(is)-1]
		body := motive(j, is, x)
		if body == nil {
			body = prelude("PUnit", u)
			if kernel.LevelEquiv(u, kernel.LZero()) {
				body = prelude("True")
			}
		}
		m := kernel.LamOver(append(is, x), body)
		args = append(args, m)
		ty = kernel.Instantiate(ty.Body(), m)
	}
	for _, tn := range ii.All {
		td, _ := env.Lookup(tn)
		tii, _ := td.Inductive()
		for _, cn := range tii.Ctors {
			cd, _ := env.Lookup(cn)
			ci, _ := cd.Ctor()
			fields, rest := open(ty.Type(), ci.NumFields)
			ihs, _ := open(rest, -1)
			body, err := minor(cn, fields, ihs)
			if err != nil {
				return nil, err
			}
			if body == nil {
				body = prelude("PUnit.Mk", u)
				if kernel.LevelEquiv(u, kernel.LZero()) {
					body = prelude("True.Intro")
				}
			}
			m := kernel.LamOver(append(fields, ihs...), body)
			args = append(args, m)
			ty = kernel.Instantiate(ty.Body(), m)
		}
	}
	return kernel.App(kernel.Const(rn, rls...), args...), nil
}

// fieldHead returns the head constant of a field type, under its Π
// binders, the number of those binders, and the head's arguments.
func fieldHead(t *kernel.Expr) (kernel.Name, int, []*kernel.Expr) {
	n := 0
	for t.Kind() == kernel.KPi {
		t = t.Body()
		n++
	}
	f, args := kernel.AppArgs(t)
	if f.Kind() != kernel.KConst {
		return kernel.Name{}, n, nil
	}
	return f.ConstName(), n, args
}

// recursive reports whether a field of type t is recursive in the group
// of the eliminator, whose types are group with the parameters params.
func recursive(t *kernel.Expr, group []kernel.Name, params []*kernel.Expr) bool {
	h, _, args := fieldHead(t)
	if !slices.Contains(group, h) || len(args) < len(params) {
		return false
	}
	for k, p := range params {
		if !kernel.Equal(args[k], p) {
			return false
		}
	}
	return true
}

// groupOf returns the types of the group of t.
func (q *conv) groupOf(t kernel.Name) []kernel.Name {
	d, _ := q.c.env.Lookup(t)
	ii, _ := d.Inductive()
	return ii.All
}

// auxIndex returns the index of the auxiliary type named n, or -1.
func (q *conv) auxIndex(n kernel.Name) int {
	return slices.IndexFunc(q.auxs, func(a *auxType) bool { return a.kname == n })
}

// toFunc builds Tree.List.ToList: X(params, is) -> List[Tree](is).
func (q *conv) toFunc(i int, done map[int]bool) (*kernel.Expr, *kernel.Expr, error) {
	a := q.auxs[i]
	xd, _ := q.c.env.Lookup(a.kname)
	xii, _ := xd.Inductive()
	np := xii.NumParams
	is, _ := open(instantiatePis(kernel.InstantiateLevelParams(xd.Type(), xd.LevelParams(), q.ls), q.params), -1)
	is = fresh(is, kernel.BImplicit)
	occAt := func(is []*kernel.Expr) *kernel.Expr { return kernel.App(q.occs[i], is...) }
	u, err := q.sort(occAt(is))
	if err != nil {
		return nil, nil, err
	}
	group := q.groupOf(a.kname)
	j := slices.Index(group, a.kname)
	rec, err := q.elim(a.kname, u, q.ls, q.params,
		func(k int, is []*kernel.Expr, _ *kernel.Expr) *kernel.Expr {
			if k == j {
				return occAt(is)
			}
			return nil
		},
		func(ctor kernel.Name, fields, ihs []*kernel.Expr) (*kernel.Expr, error) {
			if ctor.Prefix() != a.kname {
				return nil, nil
			}
			var out []*kernel.Expr
			r := 0
			for k, f := range fields {
				h, nb, args := fieldHead(f.Type())
				switch {
				case slices.Contains(group, h) && h == a.kname:
					out = append(out, ihs[r])
				case slices.Contains(group, h) && q.auxIndex(h) >= 0:
					y := q.auxIndex(h)
					if !done[y] || nb > 0 {
						return nil, errNoConversion
					}
					ton, _, _, _ := q.names(y)
					out = append(out, kernel.App(kernel.Const(h.Append(ton), q.ls...), append(append(slices.Clone(q.params), args[np:]...), f)...))
				default:
					out = append(out, f)
				}
				if slices.Contains(group, h) {
					r++
				}
				if mentionsAny(f.Type(), idsOf(fields[:k])) {
					return nil, errNoConversion
				}
			}
			cname := a.occ.ind.Append(ctor.Last())
			return kernel.App(kernel.Const(cname, q.occLevels(i)...), append(slices.Clone(q.occParams(i)), out...)...), nil
		})
	if err != nil {
		return nil, nil, err
	}
	x := kernel.NewLocal("x", kernel.BDefault, kernel.App(kernel.Const(a.kname, q.ls...), append(slices.Clone(q.params), is...)...))
	bs := append(append(slices.Clone(q.params), is...), x)
	return kernel.PiOver(bs, occAt(is)), kernel.LamOver(bs, kernel.App(rec, append(slices.Clone(is), x)...)), nil
}

// occParams returns the parameters of the occurrence of auxs[i], at
// params.
func (q *conv) occParams(i int) []*kernel.Expr {
	_, args := kernel.AppArgs(q.occs[i])
	return args
}

// occLevels returns the levels of the occurrence's type.
func (q *conv) occLevels(i int) []*kernel.Level {
	f, _ := kernel.AppArgs(q.occs[i])
	return f.Levels()
}

func idsOf(xs []*kernel.Expr) map[uint64]bool {
	ids := map[uint64]bool{}
	for _, x := range xs {
		ids[x.ID()] = true
	}
	return ids
}

// ofFunc builds Tree.List.OfList: List[Tree](is) -> X(params, is).
func (q *conv) ofFunc(i int, done map[int]bool) (*kernel.Expr, *kernel.Expr, error) {
	a := q.auxs[i]
	o := a.occ
	xd, _ := q.c.env.Lookup(a.kname)
	is, _ := open(instantiatePis(kernel.InstantiateLevelParams(xd.Type(), xd.LevelParams(), q.ls), q.params), -1)
	is = fresh(is, kernel.BImplicit)
	auxAt := func(is []*kernel.Expr) *kernel.Expr {
		return kernel.App(kernel.Const(a.kname, q.ls...), append(slices.Clone(q.params), is...)...)
	}
	u, err := q.sort(auxAt(is))
	if err != nil {
		return nil, nil, err
	}
	group := q.groupOf(o.ind)
	j := slices.Index(group, o.ind)
	pas := q.occParams(i)
	rec, err := q.elim(o.ind, u, q.occLevels(i), pas,
		func(k int, is []*kernel.Expr, _ *kernel.Expr) *kernel.Expr {
			if k == j {
				return auxAt(is)
			}
			return nil
		},
		func(ctor kernel.Name, fields, ihs []*kernel.Expr) (*kernel.Expr, error) {
			if ctor.Prefix() != o.ind {
				return nil, nil
			}
			var out []*kernel.Expr
			r := 0
			for k, f := range fields {
				h, nb, _ := fieldHead(f.Type())
				rec := recursive(f.Type(), group, pas)
				switch {
				case rec && h == o.ind && nb == 0:
					out = append(out, ihs[r])
				case rec:
					return nil, errNoConversion // another type of a mutual group
				default:
					y := q.occIndex(f.Type())
					if y < 0 {
						out = append(out, f)
						break
					}
					if !done[y] || nb > 0 {
						return nil, errNoConversion
					}
					_, ofn, _, _ := q.names(y)
					_, args := kernel.AppArgs(f.Type())
					yd, _ := q.c.env.Lookup(q.auxs[y].occ.ind)
					yii, _ := yd.Inductive()
					out = append(out, kernel.App(kernel.Const(q.auxs[y].kname.Append(ofn), q.ls...), append(append(slices.Clone(q.params), args[yii.NumParams:]...), f)...))
				}
				if rec {
					r++
				}
				if mentionsAny(f.Type(), idsOf(fields[:k])) {
					return nil, errNoConversion
				}
			}
			cname := a.kname.Append(ctor.Last())
			return kernel.App(kernel.Const(cname, q.ls...), append(slices.Clone(q.params), out...)...), nil
		})
	if err != nil {
		return nil, nil, err
	}
	x := kernel.NewLocal("x", kernel.BDefault, kernel.App(q.occs[i], is...))
	bs := append(append(slices.Clone(q.params), is...), x)
	return kernel.PiOver(bs, auxAt(is)), kernel.LamOver(bs, kernel.App(rec, append(slices.Clone(is), x)...)), nil
}

// occIndex returns the index of the auxiliary type whose occurrence t
// is, at its indices, or -1.
func (q *conv) occIndex(t *kernel.Expr) int {
	for y, occ := range q.occs {
		_, oargs := kernel.AppArgs(occ)
		f, args := kernel.AppArgs(t)
		of, _ := kernel.AppArgs(occ)
		if len(args) >= len(oargs) && kernel.Equal(f, of) && kernel.Equal(kernel.App(f, args[:len(oargs)]...), occ) {
			return y
		}
	}
	return -1
}

// congr proves head(gs) == head(fs), where es[k] proves gs[k] == fs[k],
// or is nil where gs[k] is fs[k].
func (q *conv) congr(head *kernel.Expr, fs, gs, es []*kernel.Expr) (*kernel.Expr, error) {
	at := func(k int) *kernel.Expr { // head(f<k, g≥k)
		args := slices.Clone(fs[:k])
		return kernel.App(head, append(args, gs[k:]...)...)
	}
	n := len(fs)
	B, err := q.tc.Infer(at(0))
	if err != nil {
		return nil, err
	}
	v, err := q.sort(B)
	if err != nil {
		return nil, err
	}
	var proof *kernel.Expr
	for k := range n {
		if es[k] == nil {
			continue
		}
		A := fs[k].Type()
		u, err := q.sort(A)
		if err != nil {
			return nil, err
		}
		y := kernel.NewLocal("y", kernel.BDefault, A)
		args := append(slices.Clone(fs[:k]), y)
		f := kernel.LamOver([]*kernel.Expr{y}, kernel.App(head, append(args, gs[k+1:]...)...))
		step := kernel.App(prelude("CongrArg", u, v), A, B, gs[k], fs[k], f, es[k])
		if proof == nil {
			proof = step
		} else {
			proof = kernel.App(prelude("Eq.Trans", v), B, at(0), at(k), at(k+1), proof, step)
		}
	}
	if proof == nil {
		return kernel.App(prelude("Eq.Refl", v), B, at(0)), nil
	}
	return proof, nil
}

// inverse proves To(Of(x)) == x for x of the occurrence's type, if
// toward, and Of(To(x)) == x for x of the auxiliary type otherwise.
func (q *conv) inverse(i int, toward bool, done map[int]bool) (*kernel.Expr, *kernel.Expr, error) {
	a := q.auxs[i]
	o := a.occ
	ton, ofn, _, _ := q.names(i)
	xd, _ := q.c.env.Lookup(a.kname)
	is, _ := open(instantiatePis(kernel.InstantiateLevelParams(xd.Type(), xd.LevelParams(), q.ls), q.params), -1)
	is = fresh(is, kernel.BImplicit)
	call := func(n string, is []*kernel.Expr, x *kernel.Expr) *kernel.Expr {
		return kernel.App(kernel.Const(a.kname.Append(n), q.ls...), append(append(slices.Clone(q.params), is...), x)...)
	}
	auxAt := func(is []*kernel.Expr) *kernel.Expr {
		return kernel.App(kernel.Const(a.kname, q.ls...), append(slices.Clone(q.params), is...)...)
	}
	// goal(is, x) is first(second(x)) == x.
	first, second, tname, tls, tparams := ton, ofn, o.ind, q.occLevels(i), q.occParams(i)
	xty := func(is []*kernel.Expr) *kernel.Expr { return kernel.App(q.occs[i], is...) }
	if !toward {
		first, second, tname, tls, tparams = ofn, ton, a.kname, q.ls, q.params
		xty = auxAt
	}
	goal := func(is []*kernel.Expr, x *kernel.Expr) (*kernel.Expr, error) {
		lhs := call(first, is, call(second, is, x))
		v, err := q.sort(xty(is))
		if err != nil {
			return nil, err
		}
		return kernel.App(prelude("Eq", v), xty(is), lhs, x), nil
	}
	group := q.groupOf(tname)
	j := slices.Index(group, tname)
	var gerr error
	rec, err := q.elim(tname, kernel.LZero(), tls, tparams,
		func(k int, is []*kernel.Expr, x *kernel.Expr) *kernel.Expr {
			if k != j {
				return nil
			}
			g, err := goal(is, x)
			if err != nil {
				gerr = err
				return prelude("True")
			}
			return g
		},
		func(ctor kernel.Name, fields, ihs []*kernel.Expr) (*kernel.Expr, error) {
			if ctor.Prefix() != tname {
				return nil, nil
			}
			gs := slices.Clone(fields)
			es := make([]*kernel.Expr, len(fields))
			r := 0
			for k, f := range fields {
				h, nb, args := fieldHead(f.Type())
				rec := recursive(f.Type(), group, tparams)
				y := -1
				if toward {
					y = q.occIndex(f.Type())
				} else if h != a.kname {
					y = q.auxIndex(h)
				}
				switch {
				case rec && h == tname:
					if nb > 0 {
						return nil, errNoConversion
					}
					_, fargs := kernel.AppArgs(f.Type())
					fis := fargs[len(tparams):]
					gs[k], es[k] = call(first, fis, call(second, fis, f)), ihs[r]
				case y >= 0:
					yto, yof, ytoOf, yofTo := q.names(y)
					yobj := q.c.object(q.auxs[y].kname)
					yfirst, ysecond, ythm := yto, yof, ytoOf
					if !toward {
						yfirst, ysecond, ythm = yof, yto, yofTo
					}
					if !done[y] || nb > 0 || yobj == nil || yobj.Members[ythm] == nil {
						return nil, errNoConversion
					}
					yd, _ := q.c.env.Lookup(q.auxs[y].occ.ind)
					yii, _ := yd.Inductive()
					np := yii.NumParams
					if !toward {
						np = len(q.params)
					}
					ycall := func(n string, x *kernel.Expr) *kernel.Expr {
						return kernel.App(kernel.Const(q.auxs[y].kname.Append(n), q.ls...), append(append(slices.Clone(q.params), args[np:]...), x)...)
					}
					gs[k], es[k] = ycall(yfirst, ycall(ysecond, f)), ycall(ythm, f)
				}
				if rec {
					r++
				}
			}
			head := kernel.App(kernel.Const(ctor, tls...), tparams...)
			return q.congr(head, fields, gs, es)
		})
	if err == nil {
		err = gerr
	}
	if err != nil {
		return nil, nil, err
	}
	x := kernel.NewLocal("x", kernel.BDefault, xty(is))
	g, err := goal(is, x)
	if err != nil {
		return nil, nil, err
	}
	bs := append(append(slices.Clone(q.params), is...), x)
	return kernel.PiOver(bs, g), kernel.LamOver(bs, kernel.App(rec, append(slices.Clone(is), x)...)), nil
}
