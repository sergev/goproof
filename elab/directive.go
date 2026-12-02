package elab

import (
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"

	"goproof/kernel"
	"goproof/syntax"
)

// directives runs the directives of the package, in file order, after
// the whole package has been checked (§6.11).
func (c *checker) directives() {
	for _, d := range c.decls {
		if dir, ok := d.decl.(*syntax.Directive); ok {
			// The variables it mentions are in scope (§6.4).
			d.refs = c.refs(d)
			c.file = d.file
			e, ok := c.varElab(varsOf(d), d.vars, nil, dir.Pos())
			if !ok {
				continue
			}
			restore, done := c.at(dir.Pos()), c.timed(dir.Pos(), "#"+dir.Name.Name)
			e.protect(func() {
				defer done()
				defer restore()
				e.pushVars()
				e.directive(dir)
			})
		}
	}
}

func (c *checker) printf(format string, args ...any) {
	if c.conf.Out != nil {
		fmt.Fprintf(c.conf.Out, format, args...)
	}
}

func (e *elab) directive(d *syntax.Directive) {
	name := d.Name.Name
	switch name {
	case "check", "reduce", "eval", "print", "axioms":
	default:
		e.fail(d.Name.Pos(), "unknown directive #%s", name)
	}
	if d.Arg == nil {
		e.fail(d.End(), "#%s needs an argument", name)
	}
	switch name {
	case "check":
		if obj := e.declName(d.Arg); obj != nil {
			decl := e.kernelDecl(d.Arg, obj)
			e.c.printf("%s\n", e.sigString(e.qualifiedName(d.Arg), decl.LevelParams(), decl.Type()))
			return
		}
		// Unsolved implicit arguments are shown as ?A.
		t, ty := e.elab(d.Arg, nil)
		e.resume(true)
		e.solvePostponed()
		if e.failed {
			panic(bailout{})
		}
		e.c.printf("%s : %s\n", e.str(e.instantiate(t)), e.str(e.instantiate(ty)))
	case "reduce":
		t := e.finish(e.elab(d.Arg, nil))[0]
		r, err := e.tc.Reduce(t)
		if err != nil {
			e.kernelError(d.Arg.Pos(), err)
		}
		e.c.printf("%s\n", e.str(r))
	case "eval":
		ts := e.finish(e.elab(d.Arg, nil))
		t, ty := ts[0], ts[1]
		if s := e.sortOf(d.Arg, ty); kernel.LevelEquiv(s, kernel.LZero()) {
			e.fail(d.Arg.Pos(), "cannot evaluate a proof")
		}
		if e.whnf(d.Arg.Pos(), ty).Kind() == kernel.KSort {
			e.fail(d.Arg.Pos(), "cannot evaluate a type")
		}
		r, err := e.tc.Reduce(t)
		if err != nil {
			e.kernelError(d.Arg.Pos(), err)
		}
		e.c.printf("%s\n", e.value(r))
	case "print":
		obj := e.declName(d.Arg)
		if obj == nil {
			e.fail(d.Arg.Pos(), "#print needs the name of a declaration")
		}
		e.c.printf("%s\n", e.printDecl(e.qualifiedName(d.Arg), e.kernelDecl(d.Arg, obj)))
	case "axioms":
		obj := e.declName(d.Arg)
		if obj == nil {
			e.fail(d.Arg.Pos(), "#axioms needs the name of a declaration")
		}
		decl := e.kernelDecl(d.Arg, obj)
		axioms := e.axioms(decl.Name())
		if len(axioms) == 0 {
			e.c.printf("%s depends on no axioms\n", e.qualifiedName(d.Arg))
		} else {
			e.c.printf("%s depends on axioms: %s\n", e.qualifiedName(d.Arg), strings.Join(axioms, ", "))
		}
	}
}

// declName returns the object that x names, if x is the bare name of a
// declaration, or of a member of a type's namespace.
func (e *elab) declName(x syntax.Expr) *Object {
	switch x := x.(type) {
	case *syntax.Name:
		return e.c.lookup(x.Name)
	case *syntax.Select:
		if n, ok := e.isImportName(x.X); ok {
			obj, _ := e.c.qualified(n, x.Sel)
			return obj
		}
		if m := e.qualifiedMethod(x); m != nil {
			return m
		}
		if obj := e.namespace(x.X); obj != nil {
			return e.c.method(obj, x.Sel.Name)
		}
		return e.equation(x)
	}
	return nil
}

func (e *elab) qualifiedName(x syntax.Expr) string {
	switch x := x.(type) {
	case *syntax.Name:
		return x.Name
	case *syntax.Select:
		return e.qualifiedName(x.X) + "." + x.Sel.Name
	}
	return ""
}

// kernelDecl returns the kernel declaration of obj. A declaration that
// failed has been reported: the directive is skipped.
func (e *elab) kernelDecl(x syntax.Expr, obj *Object) *kernel.Decl {
	if obj.state == stateFailed {
		panic(bailout{})
	}
	if obj.Kind == ObjField {
		e.fail(x.Pos(), "%s is a field", obj.Name)
	}
	d, ok := e.c.env.Lookup(obj.KName)
	if !ok {
		panic(bailout{})
	}
	return d
}

// sigString prints a declaration's type as a signature: name, level and
// bracket parameters, parameters, and result.
func (e *elab) sigString(name string, lparams []string, ty *kernel.Expr) string {
	var b strings.Builder
	b.WriteString(name)
	type param struct{ name, ty string }
	var implicit, explicit []param
	p := &e.c.printer
	p.taken = map[string]int{}
	p.collect(ty)
	t := ty
	for t.Kind() == kernel.KPi {
		if t.Info() != kernel.BDefault && len(explicit) > 0 {
			break
		}
		name := p.bind(t.Name(), true)
		q := param{name, p.String1(t.Type())}
		if t.Info() == kernel.BDefault {
			explicit = append(explicit, q)
		} else {
			implicit = append(implicit, q)
		}
		t = kernel.Instantiate(t.Body(), kernel.NewLocal(name, t.Info(), t.Type()))
	}
	// Consecutive parameters of the same type share it: x, y Nat.
	list := func(ps []param) string {
		var parts []string
		for i, q := range ps {
			if i+1 < len(ps) && ps[i+1].ty == q.ty {
				parts = append(parts, q.name)
			} else {
				parts = append(parts, q.name+" "+q.ty)
			}
		}
		return strings.Join(parts, ", ")
	}
	var brackets []string
	if len(lparams) > 0 {
		brackets = append(brackets, strings.Join(lparams, ", ")+" Level")
	}
	if len(implicit) > 0 {
		brackets = append(brackets, list(implicit))
	}
	if len(brackets) > 0 {
		b.WriteString("[" + strings.Join(brackets, ", ") + "]")
	}
	b.WriteString("(" + list(explicit) + ") ")
	b.WriteString(p.String1(t))
	return b.String()
}

// printDecl prints a declaration for #print.
func (e *elab) printDecl(name string, d *kernel.Decl) string {
	switch d.Kind() {
	case kernel.DDef:
		sig := e.sigString(name, d.LevelParams(), d.Type())
		return "func " + sig + " { " + e.body(d) + " }"
	case kernel.DThm:
		return "theorem " + e.sigString(name, d.LevelParams(), d.Type())
	case kernel.DAxiom:
		return "axiom " + e.sigString(name, d.LevelParams(), d.Type())
	case kernel.DInduct:
		var b strings.Builder
		b.WriteString("type " + e.sigString(name, d.LevelParams(), d.Type()) + " {\n")
		ii, _ := d.Inductive()
		for _, cn := range ii.Ctors {
			cd, _ := e.c.env.Lookup(cn)
			b.WriteString("\t" + e.sigString(cn.Last(), nil, cd.Type()) + "\n")
		}
		b.WriteString("}")
		return b.String()
	}
	return e.sigString(name, d.LevelParams(), d.Type())
}

// body prints the value of a definition under its parameters.
func (e *elab) body(d *kernel.Decl) string {
	p := &e.c.printer
	p.taken = map[string]int{}
	p.collect(d.Value())
	t, v := d.Type(), d.Value()
	for t.Kind() == kernel.KPi && v.Kind() == kernel.KLam {
		if t.Info() != kernel.BDefault && v.Info() == kernel.BDefault {
			break
		}
		name := p.bind(t.Name(), true)
		x := kernel.NewLocal(name, t.Info(), t.Type())
		t, v = kernel.Instantiate(t.Body(), x), kernel.Instantiate(v.Body(), x)
	}
	return p.String1(v)
}

// value prints a normal form as a value for #eval: numbers, Booleans,
// characters, strings, and lists, which have no literal syntax, as
// [a, b, c].
func (e *elab) value(t *kernel.Expr) string {
	switch t.Kind() {
	case kernel.KNatLit:
		return t.Nat().String()
	case kernel.KStrLit:
		return strconv.Quote(t.Str())
	}
	f, args := kernel.AppArgs(t)
	// std/rat's rationals, as n/d.
	if f.Kind() == kernel.KConst && f.ConstName().String() == `"std/rat".Rat.Mk` && len(args) == 4 {
		num, den := intValue(args[0]), args[1]
		if num != nil && den.Kind() == kernel.KNatLit {
			if den.Nat().Cmp(big.NewInt(1)) == 0 {
				return num.String()
			}
			return num.String() + "/" + den.Nat().String()
		}
	}
	switch shortName(f) {
	case "Bool.true":
		return "true"
	case "Bool.false":
		return "false"
	case "Nat.Zero":
		return "0"
	case "Int.OfNat", "Int.NegSucc":
		if v := intValue(t); v != nil {
			return v.String()
		}
	case "Char.OfNat":
		if len(args) == 1 && args[0].Kind() == kernel.KNatLit {
			if n := args[0].Nat(); n.IsInt64() && utf8.ValidRune(rune(n.Int64())) {
				return strconv.QuoteRune(rune(n.Int64()))
			}
		}
	case "String.Mk":
		if len(args) == 1 {
			if s, ok := e.stringValue(args[0]); ok {
				return strconv.Quote(s)
			}
		}
	}
	if e.listCtor(f) != "" {
		var elems []string
		for {
			g, xs := kernel.AppArgs(t)
			switch e.listCtor(g) {
			case "Nil":
				return "{" + strings.Join(elems, ", ") + "}"
			case "Cons":
				if len(xs) >= 2 {
					elems = append(elems, e.value(xs[len(xs)-2]))
					t = xs[len(xs)-1]
					continue
				}
			}
			break
		}
	}
	if v, ok := e.ctorValue(f, args); ok {
		return v
	}
	return e.str(t)
}

// listCtor returns "Nil" or "Cons" if f is a constructor of a list type
// (isList), and "" otherwise.
func (e *elab) listCtor(f *kernel.Expr) string {
	if f.Kind() != kernel.KConst {
		return ""
	}
	d, ok := e.c.env.Lookup(f.ConstName())
	if !ok {
		return ""
	}
	ci, ok := d.Ctor()
	if !ok || !e.isList(kernel.Const(ci.Induct)) {
		return ""
	}
	return []string{"Nil", "Cons"}[ci.Index]
}

// ctorValue prints a constructor application with its explicit fields as
// values, so that the lists inside are printed as literals.
func (e *elab) ctorValue(f *kernel.Expr, args []*kernel.Expr) (string, bool) {
	if f.Kind() != kernel.KConst {
		return "", false
	}
	d, ok := e.c.env.Lookup(f.ConstName())
	if !ok {
		return "", false
	}
	ci, ok := d.Ctor()
	if !ok || len(args) != ci.NumParams+ci.NumFields {
		return "", false
	}
	var fields []string
	t := d.Type()
	for i, a := range args {
		if t.Kind() != kernel.KPi {
			return "", false
		}
		if i >= ci.NumParams && t.Info() == kernel.BDefault {
			fields = append(fields, e.value(a))
		}
		t = t.Body()
	}
	head := e.str(kernel.App(f, args[:ci.NumParams]...))
	if len(fields) == 0 {
		return head, true
	}
	return head + "(" + strings.Join(fields, ", ") + ")", true
}

// stringValue decodes a list of characters.
func (e *elab) stringValue(t *kernel.Expr) (string, bool) {
	var b strings.Builder
	for {
		g, xs := kernel.AppArgs(t)
		switch shortName(g) {
		case "List.Nil":
			return b.String(), true
		case "List.Cons":
			if len(xs) != 3 {
				return "", false
			}
			c, cs := kernel.AppArgs(xs[1])
			if shortName(c) != "Char.OfNat" || len(cs) != 1 || cs[0].Kind() != kernel.KNatLit || !cs[0].Nat().IsInt64() {
				return "", false
			}
			b.WriteRune(rune(cs[0].Nat().Int64()))
			t = xs[2]
		default:
			return "", false
		}
	}
}

// axioms returns the axioms that the declaration n depends on, through
// the types and values of all the declarations it uses.
func (e *elab) axioms(n kernel.Name) []string {
	var out []string
	for _, a := range Axioms(e.c.env, n) {
		out = append(out, e.c.printer.constName(a))
	}
	slices.Sort(out)
	return out
}

// Axioms returns the axioms that the declaration n depends on, through the
// types and values of all the declarations it uses.
func Axioms(env *kernel.Env, n kernel.Name) []kernel.Name {
	seen := map[kernel.Name]bool{}
	walked := map[*kernel.Expr]bool{}
	var out []kernel.Name
	var visit func(n kernel.Name)
	var walk func(t *kernel.Expr)
	walk = func(t *kernel.Expr) {
		if walked[t] {
			return
		}
		walked[t] = true
		switch t.Kind() {
		case kernel.KConst:
			visit(t.ConstName())
		case kernel.KApp:
			walk(t.Fn())
			walk(t.Arg())
		case kernel.KLam, kernel.KPi:
			walk(t.Type())
			walk(t.Body())
		case kernel.KLet:
			walk(t.Type())
			walk(t.Value())
			walk(t.Body())
		case kernel.KProj:
			walk(t.Arg())
		}
	}
	visit = func(n kernel.Name) {
		if seen[n] {
			return
		}
		seen[n] = true
		d, ok := env.Lookup(n)
		if !ok {
			return
		}
		if d.Kind() == kernel.DAxiom {
			out = append(out, n)
		}
		walk(d.Type())
		if v := d.Value(); v != nil {
			walk(v)
		}
		switch d.Kind() {
		case kernel.DCtor:
			ci, _ := d.Ctor()
			visit(ci.Induct)
		case kernel.DRec:
			ri, _ := d.Rec()
			visit(ri.Induct)
		case kernel.DInduct:
			ii, _ := d.Inductive()
			for _, c := range ii.Ctors {
				visit(c)
			}
		}
	}
	visit(n)
	return out
}
