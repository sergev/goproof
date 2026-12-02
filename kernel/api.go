package kernel

import (
	"math/big"
	"slices"
)

// Read-only access for the elaborator. Nothing here adds declarations.

// Index returns the de Bruijn index of a KBVar, or the field index of a
// KProj.
func (e *Expr) Index() int { return e.idx }

// ID returns the identity of a KFVar.
func (e *Expr) ID() uint64 { return e.id }

// Name returns the binder name of a KLam, KPi, or KLet, or the name of a
// KFVar.
func (e *Expr) Name() string { return e.name }

// Info returns the binder info of a KLam, KPi, or KFVar.
func (e *Expr) Info() BinderInfo { return e.binfo }

// Type returns the domain of a KLam or KPi, the type of a KLet, or the
// type of a KFVar.
func (e *Expr) Type() *Expr { return e.ty }

// Body returns the body of a KLam, KPi, or KLet.
func (e *Expr) Body() *Expr { return e.body }

// Value returns the value of a KLet, or of a let-bound KFVar (else nil).
func (e *Expr) Value() *Expr { return e.val }

// Fn returns the function of a KApp.
func (e *Expr) Fn() *Expr { return e.fn }

// Arg returns the argument of a KApp, or the structure value of a KProj.
func (e *Expr) Arg() *Expr { return e.arg }

// ConstName returns the name of a KConst, or the structure of a KProj.
func (e *Expr) ConstName() Name { return e.cname }

// Levels returns the level arguments of a KConst.
func (e *Expr) Levels() []*Level { return slices.Clone(e.levels) }

// SortLevel returns the level of a KSort.
func (e *Expr) SortLevel() *Level { return e.level }

// Nat returns the value of a KNatLit.
func (e *Expr) Nat() *big.Int { return new(big.Int).Set(e.nat) }

// Str returns the value of a KStrLit.
func (e *Expr) Str() string { return e.str }

// HasFVar reports whether e contains free variables.
func (e *Expr) HasFVar() bool { return e.hasFVar }

// HasLooseBVars reports whether e contains loose bound variables.
func (e *Expr) HasLooseBVars() bool { return e.looseRange > 0 }

// HasLooseBVar reports whether BVar(i) occurs loose in e.
func (e *Expr) HasLooseBVar(i int) bool { return hasLooseBVar(e, i) }

// HasLevelParam reports whether e mentions level parameters.
func (e *Expr) HasLevelParam() bool { return e.hasLParam }

// NewLocal returns a fresh free variable with binder info bi.
func NewLocal(name string, bi BinderInfo, ty *Expr) *Expr {
	x := NewFVar(name, ty)
	x.binfo = bi
	return x
}

// AppArgs returns the head of an application and its arguments.
func AppArgs(e *Expr) (*Expr, []*Expr) { return appArgs(e) }

// Equal reports whether a and b are equal up to binder names and info.
func Equal(a, b *Expr) bool { return exprEqual(a, b) }

// Abstract replaces the free variables fvars of e by bound variables, the
// last one innermost.
func Abstract(e *Expr, fvars ...*Expr) *Expr { return abstractFVars(e, fvars) }

// Instantiate replaces the loose bound variables of e by args, the first
// arg for the outermost binder.
func Instantiate(e *Expr, args ...*Expr) *Expr { return instantiateRev(e, args) }

// LiftLoose adds n to the loose bound variables of e with index ≥ start.
func LiftLoose(e *Expr, start, n int) *Expr { return liftLoose(e, start, n) }

// PiOver returns Π(fvars). body. A let-bound variable becomes a let.
func PiOver(fvars []*Expr, body *Expr) *Expr { return closeOver(KPi, fvars, body) }

// LamOver returns λ(fvars). body. A let-bound variable becomes a let.
func LamOver(fvars []*Expr, body *Expr) *Expr { return closeOver(KLam, fvars, body) }

func closeOver(k ExprKind, fvars []*Expr, body *Expr) *Expr {
	r := abstractFVars(body, fvars)
	for i := len(fvars) - 1; i >= 0; i-- {
		x := fvars[i]
		ty := abstractFVars(x.ty, fvars[:i])
		if x.val != nil {
			r = Let(x.name, ty, abstractFVars(x.val, fvars[:i]), r)
		} else {
			r = binder(k, x.name, x.binfo, ty, r)
		}
	}
	return r
}

// InstantiateLevelParams replaces the level parameters params of e by ls.
func InstantiateLevelParams(e *Expr, params []string, ls []*Level) *Expr {
	return instantiateLevelParams(e, params, ls)
}

// LevelKind is the kind of a level.
type LevelKind uint8

const (
	LevelZero  LevelKind = LevelKind(lZero)
	LevelSucc  LevelKind = LevelKind(lSucc)
	LevelMax   LevelKind = LevelKind(lMax)
	LevelIMax  LevelKind = LevelKind(lIMax)
	LevelParam LevelKind = LevelKind(lParam)
)

// Kind returns the kind of l.
func (l *Level) Kind() LevelKind { return LevelKind(l.kind) }

// Args returns the argument of a successor, or the two of a max or imax.
func (l *Level) Args() (*Level, *Level) { return l.a, l.b }

// ParamName returns the name of a level parameter.
func (l *Level) ParamName() string { return l.name }

// Offset splits l into a base that is not a successor and an offset.
func (l *Level) Offset() (*Level, int) { return l.toOffset() }

// IsNotZero reports whether l is nonzero for every value of its parameters.
func (l *Level) IsNotZero() bool { return l.isNotZero() }

// LevelEquiv reports whether a and b are equal for all parameter values.
func LevelEquiv(a, b *Level) bool { return levelEquiv(a, b) }

// LevelGeq reports whether a ≥ b for all parameter values.
func LevelGeq(a, b *Level) bool { return levelGeq(a, b) }

// NormalizeLevel returns the normal form of l.
func NormalizeLevel(l *Level) *Level { return normalize(l) }

// InstantiateLevel replaces the level parameters params of l by ls.
func InstantiateLevel(l *Level, params []string, ls []*Level) *Level {
	return instantiateLevel(l, params, ls)
}

// TypeChecker answers questions about open terms: terms that may contain
// free variables, whose types are trusted. It never changes the
// environment. Failures come back as *Error.
type TypeChecker struct {
	c *checker
}

// NewTypeChecker returns a type checker for terms that may mention the
// level parameters lparams.
func (env *Env) NewTypeChecker(lparams []string) *TypeChecker {
	return &TypeChecker{newChecker(env, Name{}, slices.Clone(lparams))}
}

// Infer checks e and returns its type.
func (tc *TypeChecker) Infer(e *Expr) (t *Expr, err error) {
	defer catch(&err)
	if e.looseRange > 0 {
		tc.c.fail("loose bound variable", e)
	}
	return tc.c.infer(e), nil
}

// InferOnly returns the type of e, which must be well-typed.
func (tc *TypeChecker) InferOnly(e *Expr) (t *Expr, err error) {
	defer catch(&err)
	return tc.c.inferOnly(e), nil
}

// WHNF returns the weak head normal form of e.
func (tc *TypeChecker) WHNF(e *Expr) (r *Expr, err error) {
	defer catch(&err)
	return tc.c.whnf(e), nil
}

// WHNFCore returns the weak head normal form of e without unfolding
// definitions or computing on literals.
func (tc *TypeChecker) WHNFCore(e *Expr) (r *Expr, err error) {
	defer catch(&err)
	return tc.c.whnfCore(e), nil
}

// Unfold takes one step that WHNFCore does not: literal arithmetic, or
// unfolding the definition at the head of e. It returns nil if neither
// applies.
func (tc *TypeChecker) Unfold(e *Expr) (r *Expr, err error) {
	defer catch(&err)
	if r := tc.c.reduceNat(e); r != nil {
		return r, nil
	}
	return tc.c.unfold(e), nil
}

// IsDefEq reports whether a and b, which must be well-typed, are
// definitionally equal.
func (tc *TypeChecker) IsDefEq(a, b *Expr) (ok bool, err error) {
	defer catch(&err)
	return tc.c.isDefEq(a, b), nil
}

// Reduce returns the normal form of e, which must be well-typed.
func (tc *TypeChecker) Reduce(e *Expr) (r *Expr, err error) {
	defer catch(&err)
	return tc.c.reduceFull(e), nil
}

// ReduceBounded is Reduce within maxSteps steps of reduction. It returns
// ok false if they do not suffice.
func (tc *TypeChecker) ReduceBounded(e *Expr, maxSteps uint64) (r *Expr, ok bool, err error) {
	tc.c.limit = tc.c.steps + maxSteps
	defer func() { tc.c.limit = 0 }()
	r, err = tc.Reduce(e)
	if err == errLimit {
		return nil, false, nil
	}
	return r, err == nil, err
}

// Height returns the height of a definition: 1 + the largest height of
// the definitions its value uses. Other declarations have height 0.
func (d *Decl) Height() int { return d.height }

// InductiveInfo describes a type of an inductive group.
type InductiveInfo struct {
	All        []Name // the types of the group, in order
	NumParams  int
	NumIndices int
	Ctors      []Name
	Level      *Level // the universe of the type
	IsRec      bool   // some constructor has a recursive field
	IsStruct   bool   // one constructor, no indices, not recursive
}

// Inductive returns the description of an inductive type.
func (d *Decl) Inductive() (InductiveInfo, bool) {
	ii := d.ind
	if d.kind != DInduct || ii == nil {
		return InductiveInfo{}, false
	}
	return InductiveInfo{
		All: slices.Clone(ii.all), NumParams: ii.nparams, NumIndices: ii.nindices,
		Ctors: slices.Clone(ii.ctors), Level: ii.level, IsRec: ii.isRec,
		IsStruct: len(ii.all) == 1 && len(ii.ctors) == 1 && ii.nindices == 0 && !ii.isRec,
	}, true
}

// CtorInfo describes a constructor.
type CtorInfo struct {
	Induct    Name // the type it constructs
	Index     int  // position among the type's constructors
	NumParams int
	NumFields int
}

// Ctor returns the description of a constructor.
func (d *Decl) Ctor() (CtorInfo, bool) {
	ci := d.ctor
	if d.kind != DCtor || ci == nil {
		return CtorInfo{}, false
	}
	return CtorInfo{Induct: ci.induct, Index: ci.idx, NumParams: ci.nparams, NumFields: ci.nfields}, true
}

// RecInfo describes an eliminator. Its arguments are the parameters, the
// motives, the minor premises, the indices, and the major premise.
type RecInfo struct {
	Induct     Name
	NumParams  int
	NumMotives int
	NumMinors  int
	NumIndices int
	Major      int // position of the major premise
}

// Rec returns the description of an eliminator.
func (d *Decl) Rec() (RecInfo, bool) {
	ri := d.rec
	if d.kind != DRec || ri == nil {
		return RecInfo{}, false
	}
	return RecInfo{
		Induct: ri.induct, NumParams: ri.nparams, NumMotives: ri.nmotives,
		NumMinors: ri.nminors, NumIndices: ri.nindices, Major: ri.majorIdx(),
	}, true
}
