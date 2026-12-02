package elab

import (
	"math/big"

	"goproof/kernel"
	"goproof/syntax"
)

func preludeConst(name string, ls ...*kernel.Level) *kernel.Expr {
	return kernel.Const(kernel.MkName(preludePath, splitName(name)...), ls...)
}

func splitName(s string) []string {
	var out []string
	start := 0
	for i := 0; i < len(s); i++ {
		if s[i] == '.' {
			out = append(out, s[start:i])
			start = i + 1
		}
	}
	return append(out, s[start:])
}

var (
	natType  = preludeConst("Nat")
	boolType = preludeConst("Bool")
	propType = kernel.Sort(kernel.LZero())
)

// requirePrelude fails unless the prelude constant is declared: within
// the prelude, built-in syntax is available only after its declarations.
func (e *elab) requirePrelude(pos syntax.Pos, name string) {
	if _, ok := e.c.env.Lookup(kernel.MkName(preludePath, splitName(name)...)); !ok {
		e.fail(pos, "%s is not declared yet", name)
	}
}

// eq returns a == b, where a has type A.
func (e *elab) eq(pos syntax.Pos, A, a, b *kernel.Expr) *kernel.Expr {
	e.requirePrelude(pos, "Eq")
	l := e.sortOfType(pos, A)
	return kernel.App(preludeConst("Eq", l), A, a, b)
}

// sortOfType returns the universe level of the type A.
func (e *elab) sortOfType(pos syntax.Pos, A *kernel.Expr) *kernel.Level {
	s := e.whnf(pos, e.inferType(pos, A))
	if s.Kind() != kernel.KSort {
		e.fail(pos, "%s is not a type", e.str(A))
	}
	return s.SortLevel()
}

// operands elaborates the two operands of a binary operator, which have
// the same type, unknown at first.
func (e *elab) operands(x *syntax.Binary, expected *kernel.Expr) (a, b, A *kernel.Expr) {
	A = expected
	if A == nil {
		A = e.freshType(x.OpPos, "the operands of "+x.Op.String())
	}
	if isNumeral(x.X) && !isNumeral(x.Y) {
		// A numeral takes its type from the other operand (§5.7).
		b = e.check(x.Y, A)
		a = e.check(x.X, e.instantiate(A))
	} else {
		a = e.check(x.X, A)
		b = e.check(x.Y, e.instantiate(A))
	}
	return e.instantiate(a), e.instantiate(b), e.instantiate(A)
}

// isNumeral reports whether x is built from integer literals by
// arithmetic alone.
func isNumeral(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.IntLit:
		return true
	case *syntax.Paren:
		return isNumeral(x.X)
	case *syntax.Unary:
		return x.Op == syntax.Neg && isNumeral(x.X)
	case *syntax.Binary:
		switch x.Op {
		case syntax.Add, syntax.Sub, syntax.Mul, syntax.Div, syntax.Mod:
			return isNumeral(x.X) && isNumeral(x.Y)
		case syntax.Pow:
			return isNumeral(x.X)
		}
	}
	return false
}

// classOps are the members behind the operators on types other than Nat.
var classOps = map[syntax.BinaryOp]string{
	syntax.Add: "Add.add", syntax.Sub: "Sub.sub", syntax.Mul: "Mul.mul",
	syntax.Div: "Div.div", syntax.Mod: "Mod.mod", syntax.Pow: "Pow.pow",
	syntax.Lt: "LT.lt", syntax.Le: "LE.le", syntax.Gt: "LT.lt", syntax.Ge: "LE.le",
	syntax.BitAnd: "BitAnd.bitAnd", syntax.BitOr: "BitOr.bitOr", syntax.Xor: "BitXor.bitXor",
	syntax.Shl: "ShiftLeft.shiftLeft", syntax.Shr: "ShiftRight.shiftRight",
}

// classCall applies the class member name of the prelude to args, with
// its type and instance arguments inferred, and the result unified with
// result if given.
func (e *elab) classCall(pos syntax.Pos, name string, result *kernel.Expr, args ...*kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	e.requirePrelude(pos, name)
	d, _ := e.c.env.Lookup(kernel.MkName(preludePath, splitName(name)...))
	var ls []*kernel.Level
	for _, p := range d.LevelParams() {
		ls = append(ls, e.newLevelMeta(pos, p, "universe level "+p+" of "+name))
	}
	f := kernel.Const(d.Name(), ls...)
	ty := kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), ls)
	for {
		pi := e.whnf(pos, ty)
		if pi.Kind() != kernel.KPi || pi.Info() == kernel.BDefault {
			break
		}
		m := e.implicitMeta(pi, pos, f)
		f, ty = kernel.App(f, m), kernel.Instantiate(pi.Body(), m)
	}
	for _, a := range args {
		pi := e.whnf(pos, ty)
		if !e.unify(pos, pi.Type(), e.inferType(pos, a)) {
			e.fail(pos, "%s does not take %s", name, e.str(a))
		}
		f, ty = kernel.App(f, a), kernel.Instantiate(pi.Body(), a)
	}
	if result != nil && !e.unify(pos, ty, result) {
		e.fail(pos, "%s does not give %s", name, e.str(result))
	}
	e.synthInstances(false)
	return e.instantiate(f), e.instantiate(ty)
}

// prop elaborates x as a proposition. A Bool b becomes b == true (§5.7).
func (e *elab) prop(x syntax.Expr) *kernel.Expr {
	t, ty := e.elab(x, propType)
	if e.unify(x.Pos(), ty, propType) {
		return e.instantiate(t)
	}
	if e.unify(x.Pos(), ty, boolType) {
		return e.eq(x.Pos(), boolType, e.instantiate(t), preludeConst("Bool.true"))
	}
	d := e.c.errorf(x.Pos(), "%s is not a proposition", e.str(t))
	d.Notef(x.Pos(), "its type is %s", e.str(ty))
	e.failDiag(d)
	return nil
}

var natOps = map[syntax.BinaryOp]string{
	syntax.Add: "Nat.Add", syntax.Sub: "Nat.Sub", syntax.Mul: "Nat.Mul",
	syntax.Div: "Nat.Div", syntax.Mod: "Nat.Mod", syntax.Pow: "Nat.Pow",
}

// binary elaborates a binary operator (§5.7, §8.5).
func (e *elab) binary(x *syntax.Binary, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	app := func(name string, args ...*kernel.Expr) *kernel.Expr {
		e.requirePrelude(x.OpPos, name)
		return kernel.App(preludeConst(name), args...)
	}
	switch x.Op {
	case syntax.Implies:
		a, _ := e.typ(x.X)
		b, _ := e.typ(x.Y)
		t := kernel.Pi("_", kernel.BDefault, a, kernel.LiftLoose(b, 0, 1))
		return t, e.inferType(x.Pos(), t)
	case syntax.And:
		return app("And", e.prop(x.X), e.prop(x.Y)), propType
	case syntax.Or:
		return app("Or", e.prop(x.X), e.prop(x.Y)), propType
	case syntax.Iff:
		return app("Iff", e.prop(x.X), e.prop(x.Y)), propType
	case syntax.Eq, syntax.Ne:
		a, b, A := e.operands(x, nil)
		t := e.eq(x.OpPos, A, a, b)
		if x.Op == syntax.Ne {
			t = app("Not", t)
		}
		return t, propType
	case syntax.Pow:
		// The exponent is a natural number.
		a, _ := e.elab(x.X, e.arithType(x, expected))
		a = e.instantiate(a)
		A := e.instantiate(e.inferType(x.Pos(), a))
		n := e.check(x.Y, natType)
		if e.isNat(A) {
			return app("Nat.Pow", a, n), natType
		}
		return e.classCall(x.OpPos, "Pow.pow", nil, a, n)
	case syntax.Add, syntax.Sub, syntax.Mul, syntax.Div, syntax.Mod:
		a, b, A := e.operands(x, e.arithType(x, expected))
		if e.isNat(A) {
			return app(natOps[x.Op], a, b), natType
		}
		return e.classCall(x.OpPos, classOps[x.Op], nil, a, b)
	case syntax.Lt, syntax.Le, syntax.Gt, syntax.Ge:
		a, b, A := e.operands(x, nil)
		if x.Op == syntax.Gt || x.Op == syntax.Ge {
			a, b = b, a
		}
		if !e.isNat(A) {
			return e.classCall(x.OpPos, classOps[x.Op], propType, a, b)
		}
		if x.Op == syntax.Lt || x.Op == syntax.Gt {
			a = app("Nat.Add", a, kernel.NatLitU(1))
		}
		return e.eq(x.OpPos, boolType, app("Nat.Ble", a, b), preludeConst("Bool.true")), propType
	case syntax.BitAnd, syntax.BitOr, syntax.Xor:
		a, b, _ := e.operands(x, e.arithType(x, expected))
		return e.classCall(x.OpPos, classOps[x.Op], nil, a, b)
	case syntax.Shl, syntax.Shr:
		// The shift count is a natural number.
		a, _ := e.elab(x.X, e.arithType(x, expected))
		return e.classCall(x.OpPos, classOps[x.Op], nil, e.instantiate(a), e.check(x.Y, natType))
	}
	panic("unknown operator")
}

// arithType returns the expected type of an arithmetic expression x as
// the type of its operands, if x is a numeral (§5.8) and the type known.
func (e *elab) arithType(x syntax.Expr, expected *kernel.Expr) *kernel.Expr {
	if expected == nil || !isNumeral(x) || e.isMetaHead(syntax.NoPos, expected) {
		return nil
	}
	if w := e.whnf(syntax.NoPos, expected); w.Kind() == kernel.KSort || w.Kind() == kernel.KPi {
		return nil
	}
	return expected
}

// isNat reports whether A is Nat, or a metavariable, which becomes Nat:
// operands of unknown type are natural numbers, as numerals are.
func (e *elab) isNat(A *kernel.Expr) bool {
	if e.isMetaHead(syntax.NoPos, A) {
		return e.unify(syntax.NoPos, A, natType)
	}
	return e.isDefEq(syntax.NoPos, e.whnf(syntax.NoPos, A), natType)
}

// unary elaborates a unary operator.
func (e *elab) unary(x *syntax.Unary, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	if x.Op == syntax.Not {
		e.requirePrelude(x.Pos(), "Not")
		return kernel.App(preludeConst("Not"), e.prop(x.X)), propType
	}
	if x.Op == syntax.Neg {
		a, _ := e.elab(x.X, e.arithType(x, expected))
		a = e.instantiate(a)
		return e.classCall(x.Pos(), "Neg.neg", nil, a)
	}
	if x.Op == syntax.Compl {
		a, _ := e.elab(x.X, e.arithType(x, expected))
		return e.classCall(x.Pos(), "Complement.complement", nil, e.instantiate(a))
	}
	panic("unknown operator")
}

// intLit elaborates an integer literal: a Nat, until M10 (§5.8).
func (e *elab) intLit(x *syntax.IntLit, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	if expected != nil && !e.isMetaHead(x.Pos(), expected) && !e.isDefEq(x.Pos(), e.whnf(x.Pos(), expected), natType) {
		// A numeral of another type, through OfNat (§5.8).
		e.requirePrelude(x.Pos(), "Nat")
		return e.classCall(x.Pos(), "OfNat.ofNat", e.instantiate(expected), kernel.NatLit(new(big.Int).Set(x.Value)))
	}
	e.requirePrelude(x.Pos(), "Nat")
	return kernel.NatLit(new(big.Int).Set(x.Value)), natType
}

// exists elaborates exists(x A) p as Exists[A](func(x A) { p }).
func (e *elab) exists(x *syntax.Exists) (*kernel.Expr, *kernel.Expr) {
	e.requirePrelude(x.Pos(), "Exists")
	xs := e.params(x.Params, kernel.BDefault, nil)
	t := e.prop(x.Body)
	e.pop(len(xs))
	for i := len(xs) - 1; i >= 0; i-- {
		A := xs[i].Type()
		t = kernel.App(preludeConst("Exists", e.sortOfType(x.Pos(), A)), A, e.lamOver(xs[i:i+1], t))
	}
	return t, propType
}

// projection elaborates x.f, a field of a structure (§5.1), where x
// elaborates to v of type ty.
func (e *elab) projection(x *syntax.Select, v, ty *kernel.Expr) (*kernel.Expr, *kernel.Expr, bool) {
	t := e.whnf(x.Pos(), ty)
	f, args := kernel.AppArgs(t)
	if f.Kind() == kernel.KConst {
		if d, ok := e.c.env.Lookup(f.ConstName()); ok {
			if ii, ok := d.Inductive(); ok && ii.IsStruct && len(args) == ii.NumParams {
				if i := e.fieldIndex(ii, x.Sel.Name); i >= 0 {
					p := kernel.Proj(f.ConstName(), i, v)
					return p, e.inferType(x.Pos(), p), true
				}
				if p := e.promoted(x.Pos(), t, v, x.Sel.Name); p != nil {
					return p, e.inferType(x.Pos(), p), true
				}
			}
		}
	}
	return nil, nil, false
}

// fieldIndex returns the index of the named field of a structure, or -1.
func (e *elab) fieldIndex(ii kernel.InductiveInfo, name string) int {
	c, _ := e.c.env.Lookup(ii.Ctors[0])
	t := c.Type()
	for i := 0; t.Kind() == kernel.KPi; i++ {
		if i >= ii.NumParams && t.Name() == name {
			return i - ii.NumParams
		}
		t = t.Body()
	}
	return -1
}

// compositeLit elaborates T{…} or {…}: a value of a single-constructor
// type, or a list (§5.9).
func (e *elab) compositeLit(x *syntax.CompositeLit, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	var T *kernel.Expr
	switch {
	case x.Type != nil:
		T = e.literalType(x.Type)
		if expected != nil {
			e.unify(x.Pos(), T, expected) // a failure is reported below
		}
	case expected == nil:
		e.fail(x.Pos(), "cannot infer the type of {…}: give it, as in T{…}")
	case e.isMetaHead(x.Pos(), expected):
		if e.final {
			e.fail(x.Pos(), "cannot infer the type of {…}: give it, as in T{…}")
		}
		return e.postpone(x, expected)
	default:
		T = expected
	}
	return e.construct(x.Pos(), e.instantiate(T), x.Elems)
}

// literalType elaborates the type of a composite literal. Its explicit
// parameters may be left out, as in And{h1, h2}: they become
// metavariables.
func (e *elab) literalType(x syntax.Expr) *kernel.Expr {
	t, ty := e.elab(x, nil)
	for {
		pi := e.whnf(x.Pos(), ty)
		if pi.Kind() != kernel.KPi {
			break
		}
		h, _ := kernel.AppArgs(e.instantiate(t))
		m := e.newMeta(pi.Type(), x.Pos(), pi.Name(), "the parameter "+pi.Name()+" of "+e.str(h))
		t, ty = kernel.App(t, m), kernel.Instantiate(pi.Body(), m)
	}
	e.sortLevel(x, t, ty)
	return t
}

// construct builds a value of type T from the elements of a composite
// literal.
func (e *elab) construct(pos syntax.Pos, T *kernel.Expr, elems []*syntax.Element) (*kernel.Expr, *kernel.Expr) {
	t := e.whnf(pos, T)
	f, args := kernel.AppArgs(t)
	var ii kernel.InductiveInfo
	ok := false
	if f.Kind() == kernel.KConst {
		if d, found := e.c.env.Lookup(f.ConstName()); found {
			ii, ok = d.Inductive()
		}
	}
	if ok && e.isList(f) && len(args) == ii.NumParams {
		return e.listLit(ii, f, args, T, elems)
	}
	if !ok || len(ii.Ctors) != 1 || len(args) != ii.NumParams+ii.NumIndices {
		e.fail(pos, "%s is not a type with one constructor", e.str(T))
	}
	v := kernel.App(kernel.Const(ii.Ctors[0], f.Levels()...), args[:ii.NumParams]...)
	return e.fields(pos, v, T, elems)
}

// isList reports whether the type constant f is List, or an auxiliary
// type that stands for a List (§6.7.2). Its constructors are then Nil
// and Cons, in that order.
func (e *elab) isList(f *kernel.Expr) bool {
	if f.Kind() != kernel.KConst {
		return false
	}
	list := kernel.MkName(preludePath, "List")
	if f.ConstName() == list {
		return true
	}
	occ, ok := e.c.pkg.Nested[f.ConstName()]
	if !ok {
		return false
	}
	for occ.Kind() == kernel.KLam {
		occ = occ.Body()
	}
	h, _ := kernel.AppArgs(occ)
	return h.Kind() == kernel.KConst && h.ConstName() == list
}

// listLit builds Cons(e1, … Cons(en, Nil)) of type T, a list type f(args)
// of the inductive type ii.
func (e *elab) listLit(ii kernel.InductiveInfo, f *kernel.Expr, args []*kernel.Expr, T *kernel.Expr, elems []*syntax.Element) (*kernel.Expr, *kernel.Expr) {
	ls := f.Levels()
	nilC := kernel.App(kernel.Const(ii.Ctors[0], ls...), args...)
	consC := kernel.App(kernel.Const(ii.Ctors[1], ls...), args...)
	d, _ := e.c.env.Lookup(ii.Ctors[1])
	ct := instantiatePis(kernel.InstantiateLevelParams(d.Type(), d.LevelParams(), ls), args)
	A := ct.Type() // the type of the head
	vals := make([]*kernel.Expr, len(elems))
	for i, el := range elems {
		if el.Key != nil {
			e.fail(el.Key.Pos(), "a list literal has no keys")
		}
		vals[i] = e.check(el.Value, A)
	}
	v := nilC
	for i := len(vals) - 1; i >= 0; i-- {
		v = kernel.App(consC, vals[i], v)
	}
	return e.instantiate(v), e.instantiate(T)
}

// fields applies the constructor application v to the fields given by
// elems. Extra positional elements nest into the last field. Implicit
// parameters of the constructor are inferred.
func (e *elab) fields(pos syntax.Pos, v, T *kernel.Expr, elems []*syntax.Element) (*kernel.Expr, *kernel.Expr) {
	vty := e.inferType(pos, v)
	// The parameters: binder names and info of the remaining Pi.
	type field struct {
		name string
		bi   kernel.BinderInfo
	}
	var fs, explicit []field
	for t := e.whnf(pos, vty); t.Kind() == kernel.KPi; {
		fs = append(fs, field{t.Name(), t.Info()})
		if t.Info() == kernel.BDefault {
			explicit = append(explicit, field{t.Name(), t.Info()})
		}
		t = e.whnf(pos, kernel.Instantiate(t.Body(), kernel.NewLocal(t.Name(), t.Info(), t.Type())))
	}
	keyed := len(elems) > 0 && elems[0].Key != nil
	for _, el := range elems {
		if (el.Key != nil) != keyed {
			e.fail(el.Value.Pos(), "cannot mix positional and keyed elements")
		}
	}
	values := make([]syntax.Expr, len(explicit))
	var rest []*syntax.Element // extra elements for the last field
	if keyed {
		for _, el := range elems {
			i := -1
			for j, f := range explicit {
				if f.name == el.Key.Name {
					i = j
				}
			}
			if i < 0 {
				e.fail(el.Key.Pos(), "unknown field %s in %s", el.Key.Name, e.str(T))
			}
			if values[i] != nil {
				e.fail(el.Key.Pos(), "duplicate field %s", el.Key.Name)
			}
			values[i] = el.Value
		}
		for i, f := range explicit {
			if values[i] == nil {
				e.fail(pos, "missing field %s in %s", f.name, e.str(T))
			}
		}
	} else {
		if len(elems) < len(explicit) {
			e.fail(pos, "too few values in %s{…}", e.str(T))
		}
		for i := range explicit {
			values[i] = elems[i].Value
		}
		if len(elems) > len(explicit) {
			if len(explicit) == 0 {
				e.fail(elems[0].Value.Pos(), "too many values in %s{…}", e.str(T))
			}
			rest = elems[len(explicit)-1:]
		}
	}
	i := 0
	for _, f := range fs {
		pi := e.whnf(pos, e.inferType(pos, v))
		var arg *kernel.Expr
		switch {
		case f.bi != kernel.BDefault:
			arg = e.newMeta(pi.Type(), pos, f.name, "the implicit field "+f.name+" of "+e.str(T))
		case i == len(explicit)-1 && rest != nil:
			arg, _ = e.construct(rest[0].Value.Pos(), pi.Type(), rest)
			i++
		default:
			arg = e.check(values[i], pi.Type())
			i++
		}
		v = kernel.App(v, arg)
	}
	ty := e.inferType(pos, v)
	if !e.unify(pos, ty, T) {
		e.mismatch(pos, "type mismatch", e.instantiate(T), e.instantiate(ty))
	}
	return e.instantiate(v), e.instantiate(T)
}
