package kernel

import (
	"math/big"
	"sync/atomic"
)

// ExprKind is the kind of a core term (spec §8.1).
type ExprKind uint8

const (
	KBVar ExprKind = iota
	KFVar
	KSort
	KConst
	KApp
	KLam
	KPi
	KLet
	KNatLit
	KStrLit
	KProj
)

// BinderInfo records how a binder was written. The kernel ignores it.
type BinderInfo uint8

const (
	BDefault BinderInfo = iota
	BImplicit
	BInstImplicit
)

// Expr is a core term. Bound variables are de Bruijn indices; free
// variables carry their own type, and their value if they come from a let.
// Exprs are immutable.
type Expr struct {
	kind   ExprKind
	binfo  BinderInfo
	idx    int    // KBVar: index; KProj: field index
	id     uint64 // KFVar
	name   string // binder or free variable name, for printing only
	cname  Name   // KConst; KProj: structure name
	level  *Level // KSort
	levels []*Level
	fn     *Expr // KApp
	arg    *Expr // KApp; KProj: the structure value
	ty     *Expr // binder domain, let type, free variable type
	body   *Expr // KLam, KPi, KLet
	val    *Expr // KLet; KFVar: let value or nil
	nat    *big.Int
	str    string

	hash       uint64
	looseRange int // 1 + the largest loose bound variable index, or 0
	hasFVar    bool
	hasLParam  bool
}

// Kind returns the kind of e.
func (e *Expr) Kind() ExprKind { return e.kind }

// BVar returns the bound variable with de Bruijn index i.
func BVar(i int) *Expr {
	return &Expr{kind: KBVar, idx: i, hash: mix(uint64(i), 101), looseRange: i + 1}
}

var fvarCounter atomic.Uint64

// NewFVar returns a fresh free variable of type ty.
func NewFVar(name string, ty *Expr) *Expr {
	id := fvarCounter.Add(1)
	return &Expr{kind: KFVar, id: id, name: name, ty: ty, hash: mix(id, 103), hasFVar: true}
}

// NewLetFVar returns a fresh free variable of type ty with value val.
func NewLetFVar(name string, ty, val *Expr) *Expr {
	e := NewFVar(name, ty)
	e.val = val
	return e
}

// Sort returns the universe Sort(l).
func Sort(l *Level) *Expr {
	return &Expr{kind: KSort, level: l, hash: mix(l.hash, 107), hasLParam: levelHasParam(l)}
}

// Const returns the constant n instantiated with level arguments ls.
func Const(n Name, ls ...*Level) *Expr {
	h := mix(hashString(n.String()), 109)
	lp := false
	for _, l := range ls {
		h = mix(h, l.hash)
		lp = lp || levelHasParam(l)
	}
	return &Expr{kind: KConst, cname: n, levels: ls, hash: h, hasLParam: lp}
}

// App returns f applied to args in turn.
func App(f *Expr, args ...*Expr) *Expr {
	for _, a := range args {
		f = &Expr{
			kind: KApp, fn: f, arg: a,
			hash:       mix(mix(f.hash, a.hash), 113),
			looseRange: max(f.looseRange, a.looseRange),
			hasFVar:    f.hasFVar || a.hasFVar,
			hasLParam:  f.hasLParam || a.hasLParam,
		}
	}
	return f
}

func binder(k ExprKind, name string, bi BinderInfo, ty, body *Expr) *Expr {
	return &Expr{
		kind: k, name: name, binfo: bi, ty: ty, body: body,
		hash:       mix(mix(ty.hash, body.hash), uint64(k)),
		looseRange: max(ty.looseRange, body.looseRange-1),
		hasFVar:    ty.hasFVar || body.hasFVar,
		hasLParam:  ty.hasLParam || body.hasLParam,
	}
}

// Lam returns λ(name : ty). body, where body refers to the binder as BVar(0).
func Lam(name string, bi BinderInfo, ty, body *Expr) *Expr {
	return binder(KLam, name, bi, ty, body)
}

// Pi returns Π(name : ty). body, where body refers to the binder as BVar(0).
func Pi(name string, bi BinderInfo, ty, body *Expr) *Expr {
	return binder(KPi, name, bi, ty, body)
}

// Let returns let name : ty := val; body.
func Let(name string, ty, val, body *Expr) *Expr {
	return &Expr{
		kind: KLet, name: name, ty: ty, val: val, body: body,
		hash:       mix(mix(mix(ty.hash, val.hash), body.hash), 127),
		looseRange: max(ty.looseRange, val.looseRange, body.looseRange-1),
		hasFVar:    ty.hasFVar || val.hasFVar || body.hasFVar,
		hasLParam:  ty.hasLParam || val.hasLParam || body.hasLParam,
	}
}

// NatLit returns the natural number literal n. It panics if n < 0.
func NatLit(n *big.Int) *Expr {
	if n.Sign() < 0 {
		panic("kernel: negative natural number literal")
	}
	return &Expr{kind: KNatLit, nat: n, hash: mix(hashString(n.String()), 131)}
}

// NatLitU returns the natural number literal n.
func NatLitU(n uint64) *Expr { return NatLit(new(big.Int).SetUint64(n)) }

// StrLit returns the string literal s.
func StrLit(s string) *Expr {
	return &Expr{kind: KStrLit, str: s, hash: mix(hashString(s), 137)}
}

// Proj returns field i (from 0) of e, a value of structure type s.
func Proj(s Name, i int, e *Expr) *Expr {
	return &Expr{
		kind: KProj, cname: s, idx: i, arg: e,
		hash:       mix(mix(hashString(s.String()), e.hash), uint64(i)+139),
		looseRange: e.looseRange, hasFVar: e.hasFVar, hasLParam: e.hasLParam,
	}
}

func levelHasParam(l *Level) bool {
	switch l.kind {
	case lSucc:
		return levelHasParam(l.a)
	case lMax, lIMax:
		return levelHasParam(l.a) || levelHasParam(l.b)
	}
	return l.kind == lParam
}

// appFn returns the head of an application.
func appFn(e *Expr) *Expr {
	for e.kind == KApp {
		e = e.fn
	}
	return e
}

// appArgs returns the head of an application and its arguments.
func appArgs(e *Expr) (*Expr, []*Expr) {
	n := 0
	for f := e; f.kind == KApp; f = f.fn {
		n++
	}
	args := make([]*Expr, n)
	for e.kind == KApp {
		n--
		args[n] = e.arg
		e = e.fn
	}
	return e, args
}

// exprEqual reports whether a and b are equal up to binder names and
// binder info (alpha-equivalence).
func exprEqual(a, b *Expr) bool {
	if a == b {
		return true
	}
	if a.hash != b.hash || a.kind != b.kind {
		return false
	}
	switch a.kind {
	case KBVar:
		return a.idx == b.idx
	case KFVar:
		return a.id == b.id
	case KSort:
		return levelEqual(a.level, b.level)
	case KConst:
		if a.cname != b.cname || len(a.levels) != len(b.levels) {
			return false
		}
		for i := range a.levels {
			if !levelEqual(a.levels[i], b.levels[i]) {
				return false
			}
		}
		return true
	case KApp:
		return exprEqual(a.fn, b.fn) && exprEqual(a.arg, b.arg)
	case KLam, KPi:
		return exprEqual(a.ty, b.ty) && exprEqual(a.body, b.body)
	case KLet:
		return exprEqual(a.ty, b.ty) && exprEqual(a.val, b.val) && exprEqual(a.body, b.body)
	case KNatLit:
		return a.nat.Cmp(b.nat) == 0
	case KStrLit:
		return a.str == b.str
	case KProj:
		return a.cname == b.cname && a.idx == b.idx && exprEqual(a.arg, b.arg)
	}
	return false
}

type replaceKey struct {
	e     *Expr
	depth int
}

// replace rebuilds e bottom-up. For each subterm at binder depth d, f
// returns a replacement and true, or false to descend into it. Shared
// subterms are visited once per depth.
func replace(e *Expr, f func(e *Expr, d int) (*Expr, bool)) *Expr {
	cache := map[replaceKey]*Expr{}
	var walk func(e *Expr, d int) *Expr
	walk = func(e *Expr, d int) *Expr {
		if r, ok := f(e, d); ok {
			return r
		}
		key := replaceKey{e, d}
		if r, ok := cache[key]; ok {
			return r
		}
		r := e
		switch e.kind {
		case KApp:
			fn, arg := walk(e.fn, d), walk(e.arg, d)
			if fn != e.fn || arg != e.arg {
				r = App(fn, arg)
			}
		case KLam, KPi:
			ty, body := walk(e.ty, d), walk(e.body, d+1)
			if ty != e.ty || body != e.body {
				r = binder(e.kind, e.name, e.binfo, ty, body)
			}
		case KLet:
			ty, val, body := walk(e.ty, d), walk(e.val, d), walk(e.body, d+1)
			if ty != e.ty || val != e.val || body != e.body {
				r = Let(e.name, ty, val, body)
			}
		case KProj:
			if arg := walk(e.arg, d); arg != e.arg {
				r = Proj(e.cname, e.idx, arg)
			}
		}
		cache[key] = r
		return r
	}
	return walk(e, 0)
}

// liftLoose adds n to the loose bound variables of e with index ≥ start.
func liftLoose(e *Expr, start, n int) *Expr {
	if n == 0 || e.looseRange <= start {
		return e
	}
	return replace(e, func(e *Expr, d int) (*Expr, bool) {
		if e.looseRange <= start+d {
			return e, true
		}
		if e.kind == KBVar {
			return BVar(e.idx + n), true
		}
		return nil, false
	})
}

// instantiateRev replaces the loose bound variables 0..len(subst)-1 of e:
// BVar(j) becomes subst[len(subst)-1-j], so subst lists the values of the
// outermost binder first. Higher indices are lowered by len(subst).
func instantiateRev(e *Expr, subst []*Expr) *Expr {
	n := len(subst)
	if n == 0 || e.looseRange == 0 {
		return e
	}
	return replace(e, func(e *Expr, d int) (*Expr, bool) {
		if e.looseRange <= d {
			return e, true
		}
		if e.kind == KBVar {
			j := e.idx - d
			if j < n {
				return liftLoose(subst[n-1-j], 0, d), true
			}
			return BVar(e.idx - n), true
		}
		return nil, false
	})
}

// instantiate1 replaces BVar(0) of e by v.
func instantiate1(e, v *Expr) *Expr { return instantiateRev(e, []*Expr{v}) }

// abstractFVars replaces the free variables fvars of e by bound
// variables: fvars[i] becomes BVar(len(fvars)-1-i) at the top level, so
// the last free variable is bound innermost.
func abstractFVars(e *Expr, fvars []*Expr) *Expr {
	n := len(fvars)
	if n == 0 || !e.hasFVar {
		return e
	}
	return replace(e, func(e *Expr, d int) (*Expr, bool) {
		if !e.hasFVar {
			return e, true
		}
		if e.kind == KFVar {
			for i := n - 1; i >= 0; i-- {
				if fvars[i].id == e.id {
					return BVar(d + n - 1 - i), true
				}
			}
			return e, true
		}
		return nil, false
	})
}

// instantiateLevelParams replaces the level parameters params by ls.
func instantiateLevelParams(e *Expr, params []string, ls []*Level) *Expr {
	if len(params) == 0 || !e.hasLParam {
		return e
	}
	return replace(e, func(e *Expr, d int) (*Expr, bool) {
		switch {
		case !e.hasLParam:
			return e, true
		case e.kind == KSort:
			return Sort(instantiateLevel(e.level, params, ls)), true
		case e.kind == KConst:
			out := make([]*Level, len(e.levels))
			for i, l := range e.levels {
				out[i] = instantiateLevel(l, params, ls)
			}
			return Const(e.cname, out...), true
		}
		return nil, false
	})
}

// hasLooseBVar reports whether BVar(i) occurs loose in e.
func hasLooseBVar(e *Expr, i int) bool {
	found := false
	replace(e, func(e *Expr, d int) (*Expr, bool) {
		if found || e.looseRange <= i+d {
			return e, true
		}
		if e.kind == KBVar && e.idx == i+d {
			found = true
			return e, true
		}
		return nil, false
	})
	return found
}
