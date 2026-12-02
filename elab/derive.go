package elab

import (
	"fmt"
	"strings"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

// Deriving (§6.10). @derive(C, …) on a type T declares an instance T.C
// of each class. The elaborator writes it as Goproof source, parses it,
// and elaborates it as the user's code, right after T is added, so the
// kernel checks it as any other declaration:
//
//   - DecidableEq: a method T.DecEq, a switch on both values with a case
//     per pair of constructors, and the instance T.DecidableEq of it.
//     Recursive fields call T.DecEq, by structural recursion.
//   - Inhabited: the instance T.Inhabited, the first constructor whose
//     fields all have a Default, first without instances of T's type
//     parameters, then with them.

// deriveClasses lists the classes that @derive accepts.
var deriveClasses = []string{"DecidableEq", "Inhabited"}

// checkDerive checks the arguments of @derive on d.
func (c *checker) checkDerive(a *syntax.Attribute, d syntax.Decl) {
	td, ok := d.(*syntax.TypeDecl)
	if ok {
		switch td.Spec.(type) {
		case *syntax.Inductive, *syntax.Struct:
		default:
			ok = false
		}
	}
	if !ok {
		c.errorf(a.Pos(), "@derive applies only to inductive types and structures")
		return
	}
	if len(a.Args) == 0 {
		c.errorf(a.Pos(), "@derive takes the classes to derive: %s", strings.Join(deriveClasses, ", "))
	}
	seen := map[string]bool{}
	for _, x := range a.Args {
		n, ok := x.(*syntax.Name)
		switch {
		case !ok:
			c.errorf(x.Pos(), "@derive takes the names of classes")
		case !contains(deriveClasses, n.Name):
			c.errorf(x.Pos(), "@derive cannot derive %s: it derives %s", n.Name, strings.Join(deriveClasses, " and "))
		case seen[n.Name]:
			c.errorf(x.Pos(), "%s derived twice", n.Name)
		}
		if ok {
			seen[n.Name] = true
		}
	}
}

func contains(list []string, s string) bool {
	for _, x := range list {
		if x == s {
			return true
		}
	}
	return false
}

// derive runs the @derive attributes of the type of di, once it is added.
func (c *checker) derive(di *declInfo) {
	for _, a := range di.decl.Common().Attrs {
		if a.Name.Name != "derive" {
			continue
		}
		seen := map[string]bool{}
		for _, x := range a.Args {
			if n, ok := x.(*syntax.Name); ok && contains(deriveClasses, n.Name) && !seen[n.Name] {
				seen[n.Name] = true
				c.deriveClass(di, n.Name, x.Pos())
			}
		}
	}
}

// deriveInfo is what the generated source needs of a type.
type deriveInfo struct {
	name    string   // the type's name in its package
	lps     []string // level parameters
	params  []string // parameter names
	ptypes  []string // their types, as source
	isType  []bool   // whether a parameter is a type, which gets an instance
	ctors   []deriveCtor
	indices int
}

type deriveCtor struct {
	name      string
	fields    int
	recursive []bool // a field of the type itself
	proof     []bool // a field that is a proof
}

// deriveClass declares the instance T.class of the type of di.
func (c *checker) deriveClass(di *declInfo, class string, pos syntax.Pos) {
	obj := di.obj
	if obj.Members[class] != nil {
		c.errorf(pos, "@derive(%s): %s already has an instance %s.%s", class, obj.Name, obj.Name, class)
		return
	}
	info, ok := c.deriveInfoOf(obj, pos)
	if !ok {
		return
	}
	if info.indices > 0 {
		c.errorf(pos, "@derive(%s): %s is an inductive family: deriving needs a type without indices", class, obj.Name)
		return
	}
	switch class {
	case "DecidableEq":
		var errs []*diag.Diagnostic
		if c.deriveRun(di, pos, info.decEqSource(c.pkg.Name), &errs) {
			return
		}
		d := c.errorf(pos, "@derive(DecidableEq): cannot derive DecidableEq[%s]", obj.Name)
		if len(errs) > 0 {
			d.Notef(pos, "%s", errs[0].Msg)
		}
	case "Inhabited":
		if len(info.ctors) == 0 {
			c.errorf(pos, "@derive(Inhabited): %s has no constructor, so no value", obj.Name)
			return
		}
		for _, ct := range info.ctors {
			for _, insts := range []bool{false, true} {
				var errs []*diag.Diagnostic
				if c.deriveRun(di, pos, info.inhabitedSource(c.pkg.Name, ct, insts), &errs) {
					return
				}
			}
		}
		c.errorf(pos, "@derive(Inhabited): no constructor of %s has fields that all have a Default value", obj.Name)
	}
}

// deriveInfoOf reads the parameters and constructors of the type obj from
// its kernel declaration.
func (c *checker) deriveInfoOf(obj *Object, pos syntax.Pos) (*deriveInfo, bool) {
	d, ok := c.env.Lookup(obj.KName)
	if !ok {
		return nil, false
	}
	ii, ok := d.Inductive()
	if !ok {
		return nil, false
	}
	e := c.newElab(d.LevelParams())
	info := &deriveInfo{name: obj.Name, lps: d.LevelParams(), indices: ii.NumIndices}
	ok = e.protect(func() {
		ty := d.Type()
		var locals []*kernel.Expr
		for i := 0; i < ii.NumParams; i++ {
			ty = e.whnf(pos, ty)
			x := kernel.NewLocal(ty.Name(), ty.Info(), ty.Type())
			info.params = append(info.params, ty.Name())
			info.ptypes = append(info.ptypes, e.str(ty.Type()))
			info.isType = append(info.isType, e.whnf(pos, ty.Type()).Kind() == kernel.KSort)
			locals = append(locals, x)
			ty = kernel.Instantiate(ty.Body(), x)
		}
		for _, cn := range ii.Ctors {
			cd, _ := c.env.Lookup(cn)
			ct := deriveCtor{name: cn.Last()}
			t := kernel.InstantiateLevelParams(cd.Type(), cd.LevelParams(), levelsOf(d.LevelParams()))
			for _, x := range locals {
				t = kernel.Instantiate(e.whnf(pos, t).Body(), x)
			}
			for {
				t = e.whnf(pos, t)
				if t.Kind() != kernel.KPi {
					break
				}
				f, _ := kernel.AppArgs(e.whnf(pos, t.Type()))
				ct.recursive = append(ct.recursive, f.Kind() == kernel.KConst && f.ConstName() == obj.KName)
				ct.proof = append(ct.proof, e.isProp(&syntax.Name{}, t.Type()))
				ct.fields++
				t = kernel.Instantiate(t.Body(), kernel.NewLocal(t.Name(), t.Info(), t.Type()))
			}
			info.ctors = append(info.ctors, ct)
		}
	})
	return info, ok
}

func levelsOf(lps []string) []*kernel.Level {
	var ls []*kernel.Level
	for _, p := range lps {
		ls = append(ls, kernel.LParam(p))
	}
	return ls
}

// header returns "[u Level, A Type(u), …" with extra parameters, and the
// type applied to its parameters, "T[A, …]".
func (info *deriveInfo) header(extra []string) (params, typ string) {
	var ps []string
	if len(info.lps) > 0 {
		ps = append(ps, strings.Join(info.lps, ", ")+" Level")
	}
	for i, p := range info.params {
		ps = append(ps, p+" "+info.ptypes[i])
	}
	ps = append(ps, extra...)
	typ = info.name
	if len(info.params) > 0 {
		typ += "[" + strings.Join(info.params, ", ") + "]"
	}
	if len(ps) == 0 {
		return "", typ
	}
	return "[" + strings.Join(ps, ", ") + "]", typ
}

// instances returns an instance parameter of class for each type
// parameter.
func (info *deriveInfo) instances(class string) []string {
	var out []string
	for i, p := range info.params {
		if info.isType[i] {
			out = append(out, fmt.Sprintf("derived%d %s[%s]", i, class, p))
		}
	}
	return out
}

// decEqSource is the source of T.DecEq and T.DecidableEq.
func (info *deriveInfo) decEqSource(pkg string) string {
	var b strings.Builder
	insts := info.instances("DecidableEq")
	params, typ := info.header(insts)
	fmt.Fprintf(&b, "package %s\n\n", pkg)
	fmt.Fprintf(&b, "func (a %s) DecEq%s(b %s) Decidable[a == b] {\n\tswitch a, b {\n", typ, params, typ)
	pat := func(ct deriveCtor, v string) string {
		if ct.fields == 0 {
			return ct.name
		}
		var xs []string
		for k := 0; k < ct.fields; k++ {
			if v == "_" {
				xs = append(xs, "_")
			} else {
				xs = append(xs, fmt.Sprintf("%s%d", v, k))
			}
		}
		return ct.name + "(" + strings.Join(xs, ", ") + ")"
	}
	for i, ci := range info.ctors {
		for j, cj := range info.ctors {
			if i != j {
				fmt.Fprintf(&b, "\tcase %s, %s: Decidable.IsFalse(proof { intro h; injection h })\n", pat(ci, "_"), pat(cj, "_"))
				continue
			}
			var ds []string
			for k := 0; k < ci.fields; k++ {
				switch {
				case ci.proof[k]:
				case ci.recursive[k]:
					ds = append(ds, fmt.Sprintf("x%d.DecEq(y%d)", k, k))
				default:
					ds = append(ds, fmt.Sprintf("DecidableEq.decEq(x%d, y%d)", k, k))
				}
			}
			var v string
			switch len(ds) {
			case 0:
				v = "Decidable.IsTrue(Eq.Refl)"
			default:
				d := ds[len(ds)-1]
				for k := len(ds) - 2; k >= 0; k-- {
					d = fmt.Sprintf("AndDec[dp: %s, dq: %s]", ds[k], d)
				}
				v = fmt.Sprintf("DecOfIff[d: %s](proof { simp })", d)
			}
			fmt.Fprintf(&b, "\tcase %s, %s: %s\n", pat(ci, "x"), pat(ci, "y"), v)
		}
	}
	b.WriteString("\t}\n}\n\n")
	fmt.Fprintf(&b, "instance DecidableEq%s DecidableEq[%s] {decEq: func(a, b %s) Decidable[a == b] { a.DecEq(b) }}\n", params, typ, typ)
	return b.String()
}

// inhabitedSource is the source of T.Inhabited by the constructor ct, with
// instances of the type parameters if insts.
func (info *deriveInfo) inhabitedSource(pkg string, ct deriveCtor, insts bool) string {
	var extra []string
	if insts {
		extra = info.instances("Inhabited")
	}
	params, typ := info.header(extra)
	v := info.name + "." + ct.name
	if ct.fields > 0 {
		v += "(" + strings.TrimSuffix(strings.Repeat("Default, ", ct.fields), ", ") + ")"
	}
	return fmt.Sprintf("package %s\n\ninstance Inhabited%s Inhabited[%s] {Default: %s}\n", pkg, params, typ, v)
}

// deriveRun parses src and elaborates its declarations as members of the
// type of di. It reports whether all were added; if not, their errors
// are in errs, and nothing is reported.
func (c *checker) deriveRun(di *declInfo, pos syntax.Pos, src string, errs *[]*diag.Diagnostic) bool {
	obj := di.obj
	f, perrs := syntax.ParseFile(c.fset, fmt.Sprintf("<%s derived>", obj.Name), []byte(src))
	if len(perrs) > 0 {
		if strict {
			panic(fmt.Sprintf("derived source does not parse: %s\n%s", perrs[0].Msg, src))
		}
		return false
	}
	diags := c.diags
	c.diags = diag.NewList(c.fset)
	defer func() {
		*errs = c.diags.Diagnostics()
		c.diags = diags
	}()
	file := c.file
	defer func() { c.file = file }()
	var added []*Object
	ok := true
	for _, d := range f.Decls {
		var m *Object
		switch d := d.(type) {
		case *syntax.FuncDecl:
			m = &Object{Kind: ObjFunc, Name: d.Name.Name, Pos: pos}
			c.file = di.file
			c.bindMethod(m, d.Recv, d.Name)
		case *syntax.InstanceDecl:
			m = &Object{Kind: ObjInstance, Name: obj.Name + "." + d.Name.Name, KName: obj.KName.Append(d.Name.Name), Pos: pos, Parent: obj}
		}
		if m == nil || m.state == stateFailed {
			ok = false
			break
		}
		g := &group{decls: []*declInfo{{decl: d, file: di.file, obj: m}}, recursive: true}
		if _, isInst := d.(*syntax.InstanceDecl); isInst {
			g.recursive = false
		}
		c.file = di.file
		c.elabGroup(g)
		if m.state != stateDone || c.diags.ErrorCount() > 0 {
			ok = false
			break
		}
		added = append(added, m)
	}
	if !ok {
		// Retract what was declared: the methods by name. Definitions in
		// the environment stay, unreachable.
		for _, m := range added {
			c.forget(m)
		}
		return false
	}
	for _, m := range added {
		if m.Kind == ObjInstance {
			if obj.Members == nil {
				obj.Members = map[string]*Object{}
			}
			obj.Members[strings.TrimPrefix(m.Name, obj.Name+".")] = m
		}
	}
	return true
}

// forget removes a method or instance that deriving declared.
func (c *checker) forget(m *Object) {
	if ms := c.pkg.Methods[m.Parent]; ms != nil && ms[m.Name] == m {
		delete(ms, m.Name)
	}
	for i, in := range c.pkg.Instances {
		if in.Obj == m {
			c.pkg.Instances = append(c.pkg.Instances[:i], c.pkg.Instances[i+1:]...)
			break
		}
	}
}
