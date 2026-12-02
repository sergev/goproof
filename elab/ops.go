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
func (e *elab) operands(x *syntax.Binary) (a, b, A *kernel.Expr) {
	A = e.freshType(x.OpPos, "the operands of "+x.Op.String())
	a = e.check(x.X, A)
	b = e.check(x.Y, A)
	return e.instantiate(a), e.instantiate(b), e.instantiate(A)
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
func (e *elab) binary(x *syntax.Binary) (*kernel.Expr, *kernel.Expr) {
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
		a, b, A := e.operands(x)
		t := e.eq(x.OpPos, A, a, b)
		if x.Op == syntax.Ne {
			t = app("Not", t)
		}
		return t, propType
	case syntax.Add, syntax.Sub, syntax.Mul, syntax.Div, syntax.Mod, syntax.Pow:
		a, b := e.natOperands(x)
		return app(natOps[x.Op], a, b), natType
	case syntax.Lt, syntax.Le, syntax.Gt, syntax.Ge:
		a, b := e.natOperands(x)
		if x.Op == syntax.Gt || x.Op == syntax.Ge {
			a, b = b, a
		}
		if x.Op == syntax.Lt || x.Op == syntax.Gt {
			a = app("Nat.Add", a, kernel.NatLitU(1))
		}
		return e.eq(x.OpPos, boolType, app("Nat.Ble", a, b), preludeConst("Bool.true")), propType
	}
	e.c.unsupported(x.OpPos, "operator "+x.Op.String()+" is", "M10")
	panic(bailout{})
}

// natOperands elaborates the operands of an arithmetic or comparison
// operator. Until M10, they must be natural numbers.
func (e *elab) natOperands(x *syntax.Binary) (*kernel.Expr, *kernel.Expr) {
	a, b, A := e.operands(x)
	if !e.unify(x.OpPos, A, natType) {
		e.c.unsupported(x.OpPos, "operator "+x.Op.String()+" on "+e.str(A)+" is", "M10")
		panic(bailout{})
	}
	return a, b
}

// unary elaborates a unary operator.
func (e *elab) unary(x *syntax.Unary) (*kernel.Expr, *kernel.Expr) {
	if x.Op == syntax.Not {
		e.requirePrelude(x.Pos(), "Not")
		return kernel.App(preludeConst("Not"), e.prop(x.X)), propType
	}
	e.c.unsupported(x.Pos(), "operator "+x.Op.String()+" is", "M10")
	panic(bailout{})
}

// intLit elaborates an integer literal: a Nat, until M10 (§5.8).
func (e *elab) intLit(x *syntax.IntLit, expected *kernel.Expr) (*kernel.Expr, *kernel.Expr) {
	if expected != nil && !e.isMetaHead(x.Pos(), expected) && !e.unify(x.Pos(), expected, natType) {
		e.c.unsupported(x.Pos(), "numerals of type "+e.str(expected)+" are", "M10")
		panic(bailout{})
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
// type (§5.9).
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
	case !e.final && e.isMetaHead(x.Pos(), expected):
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
		m := e.newMeta(pi.Type(), x.Pos(), pi.Name(), pi.Name())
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
	if !ok || len(ii.Ctors) != 1 || len(args) != ii.NumParams+ii.NumIndices {
		e.fail(pos, "%s is not a type with one constructor", e.str(T))
	}
	v := kernel.App(kernel.Const(ii.Ctors[0], f.Levels()...), args[:ii.NumParams]...)
	return e.fields(pos, v, T, elems)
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
			arg = e.newMeta(pi.Type(), pos, f.name, f.name)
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
