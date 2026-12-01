package elab

import (
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// Equation theorems of recursive functions (§8.6) live in the namespace
// of their function: f.Eq1, f.Eq2, …, and f.Unfold.

// isEquationName reports whether s is reserved in a function's namespace.
func isEquationName(s string) bool {
	if s == "Unfold" {
		return true
	}
	n, ok := strings.CutPrefix(s, "Eq")
	if !ok || n == "" || n[0] == '0' {
		return false
	}
	for _, r := range n {
		if r < '0' || r > '9' {
			return false
		}
	}
	return true
}

// addEquation adds the theorem name: ty, proved by val, to the namespace
// of the function obj.
func (c *checker) addEquation(obj *Object, name string, lps []string, ty, val *kernel.Expr) error {
	kn := obj.KName.Append(name)
	if err := c.env.AddTheorem(kn, lps, ty, val); err != nil {
		return err
	}
	if obj.Members == nil {
		obj.Members = map[string]*Object{}
	}
	obj.Members[name] = &Object{Kind: ObjTheorem, Name: name, KName: kn, Pos: obj.Pos, Parent: obj, state: stateDone}
	return nil
}

// equationHook, if set, runs after a group of functions is added. Tests
// use it to declare equations by hand.
var equationHook func(c *checker, objs []*Object)

// equations adds the equation theorems of a group of functions just added.
func (c *checker) equations(ms []*member) {
	if equationHook != nil {
		var objs []*Object
		for _, m := range ms {
			objs = append(objs, m.di.obj)
		}
		equationHook(c, objs)
	}
}

// funcNamespace returns the function or theorem that x names, as f or
// T.f, if no local shadows it.
func (e *elab) funcNamespace(x syntax.Expr) *Object {
	var obj *Object
	switch x := x.(type) {
	case *syntax.Name:
		if e.local(x.Name) != nil {
			return nil
		}
		obj = e.c.lookup(x.Name)
	case *syntax.Select:
		if t := e.namespace(x.X); t != nil {
			obj = e.c.method(t, x.Sel.Name)
		}
	}
	if obj != nil && (obj.Kind == ObjFunc || obj.Kind == ObjTheorem) {
		return obj
	}
	return nil
}

// equation resolves f.Eq1 or T.f.Eq1: a member of a function's namespace.
// It returns nil if x.X is not a function, or x.Sel is neither a member
// nor a reserved name, so that x is a selector on a value.
func (e *elab) equation(x *syntax.Select) *Object {
	f := e.funcNamespace(x.X)
	if f == nil {
		return nil
	}
	if m := f.Members[x.Sel.Name]; m != nil {
		return m
	}
	if isEquationName(x.Sel.Name) {
		e.fail(x.Sel.Pos(), "undefined: %s.%s", e.qualifiedName(x.X), x.Sel.Name)
	}
	return nil
}
