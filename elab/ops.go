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

// needsExpected reports whether x cannot be elaborated without an
// expected type: an unqualified constructor, an anonymous constructor, a
// hole, or sorry (§5.7).
func (e *elab) needsExpected(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Paren:
		return e.needsExpected(x.X)
	case *syntax.Call:
		return e.needsExpected(x.Fun)
	case *syntax.Bracket:
		return e.needsExpected(x.X)
	case *syntax.Name:
		return e.local(x.Name) == nil && e.c.lookup(x.Name) == nil
	case *syntax.CompositeLit:
		return x.Type == nil
	case *syntax.Sorry, *syntax.Hole:
		return true
	}
	return false
}

// operands elaborates the two operands of a binary operator, which have
// the same type: each supplies the expected type of the other.
func (e *elab) operands(x *syntax.Binary) (a, b, A *kernel.Expr) {
	if e.needsExpected(x.X) && !e.needsExpected(x.Y) {
		b, A = e.elab(x.Y, nil)
		return e.check(x.X, A), b, A
	}
	a, A = e.elab(x.X, nil)
	return a, e.check(x.Y, A), A
}

// prop elaborates x as a proposition. A Bool b becomes b == true (§5.7).
func (e *elab) prop(x syntax.Expr) *kernel.Expr {
	t, ty := e.elab(x, propType)
	if e.isDefEq(x.Pos(), ty, propType) {
		return t
	}
	if e.isDefEq(x.Pos(), ty, boolType) {
		return e.eq(x.Pos(), boolType, t, preludeConst("Bool.true"))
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
	if !e.isDefEq(x.OpPos, A, natType) {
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
	if expected != nil && !e.isDefEq(x.Pos(), expected, natType) {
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
		t = kernel.App(preludeConst("Exists", e.sortOfType(x.Pos(), A)), A, kernel.LamOver(xs[i:i+1], t))
	}
	return t, propType
}

// projection elaborates x.f, a field of a structure (§5.1).
func (e *elab) projection(x *syntax.Select) (*kernel.Expr, *kernel.Expr) {
	v, ty := e.elab(x.X, nil)
	t := e.whnf(x.Pos(), ty)
	f, args := kernel.AppArgs(t)
	if f.Kind() == kernel.KConst {
		if d, ok := e.c.env.Lookup(f.ConstName()); ok {
			if ii, ok := d.Inductive(); ok && ii.IsStruct && len(args) == ii.NumParams {
				if i := e.fieldIndex(ii, x.Sel.Name); i >= 0 {
					p := kernel.Proj(f.ConstName(), i, v)
					return p, e.inferType(x.Pos(), p)
				}
			}
		}
	}
	e.fail(x.Sel.Pos(), "%s has no field %s", e.str(ty), x.Sel.Name)
	return nil, nil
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
	if x.Type != nil && expected != nil && e.sameType(x.Type, expected) {
		// And{h1, h2} against a && b takes the parameters from a && b.
		T = expected
	} else if x.Type != nil {
		T, _ = e.typ(x.Type)
	} else if expected != nil {
		T = expected
	} else {
		e.fail(x.Pos(), "cannot infer the type of {…}: give it, as in T{…}")
	}
	return e.construct(x.Pos(), T, x.Elems)
}

// sameType reports whether x names the type at the head of expected,
// without arguments.
func (e *elab) sameType(x syntax.Expr, expected *kernel.Expr) bool {
	n, ok := x.(*syntax.Name)
	if !ok || e.local(n.Name) != nil {
		return false
	}
	obj := e.c.lookup(n.Name)
	if obj == nil || !isInductive(obj) {
		return false
	}
	f, _ := kernel.AppArgs(e.whnf(x.Pos(), expected))
	return f.Kind() == kernel.KConst && f.ConstName() == obj.KName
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
// elems. Extra positional elements nest into the last field.
func (e *elab) fields(pos syntax.Pos, v, T *kernel.Expr, elems []*syntax.Element) (*kernel.Expr, *kernel.Expr) {
	vty := e.inferType(pos, v)
	// The fields: binder names and info of the remaining Pi.
	type field struct {
		name string
		bi   kernel.BinderInfo
	}
	var fs []field
	for t := e.whnf(pos, vty); t.Kind() == kernel.KPi; {
		fs = append(fs, field{t.Name(), t.Info()})
		t = e.whnf(pos, kernel.Instantiate(t.Body(), kernel.NewLocal(t.Name(), t.Info(), t.Type())))
	}
	for _, f := range fs {
		if f.bi != kernel.BDefault {
			e.fail(pos, "cannot infer %s: implicit arguments are inferred from M5", f.name)
		}
	}
	keyed := len(elems) > 0 && elems[0].Key != nil
	for _, el := range elems[1:] {
		if (el.Key != nil) != keyed {
			e.fail(el.Value.Pos(), "cannot mix positional and keyed elements")
		}
	}
	values := make([]syntax.Expr, len(fs))
	var rest []*syntax.Element // extra elements for the last field
	if keyed {
		for _, el := range elems {
			i := -1
			for j, f := range fs {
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
		for i, f := range fs {
			if values[i] == nil {
				e.fail(pos, "missing field %s in %s", f.name, e.str(T))
			}
		}
	} else {
		if len(elems) < len(fs) {
			e.fail(pos, "too few values in %s{…}", e.str(T))
		}
		for i := range fs {
			values[i] = elems[i].Value
		}
		if len(elems) > len(fs) {
			if len(fs) == 0 {
				e.fail(elems[0].Value.Pos(), "too many values in %s{…}", e.str(T))
			}
			rest = elems[len(fs)-1:]
		}
	}
	for i := range fs {
		pi := e.whnf(pos, e.inferType(pos, v))
		var arg *kernel.Expr
		if i == len(fs)-1 && rest != nil {
			arg, _ = e.construct(rest[0].Value.Pos(), pi.Type(), rest)
		} else {
			arg = e.check(values[i], pi.Type())
		}
		v = kernel.App(v, arg)
	}
	ty := e.inferType(pos, v)
	if !e.isDefEq(pos, ty, T) {
		e.mismatch(pos, "type mismatch", T, ty)
	}
	return v, T
}
