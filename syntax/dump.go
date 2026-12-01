package syntax

import (
	"fmt"
	"io"
	"math/big"
	"reflect"
	"strings"
)

var (
	posType   = reflect.TypeFor[Pos]()
	spanType  = reflect.TypeFor[Span]()
	identType = reflect.TypeFor[*Ident]()
	pathType  = reflect.TypeFor[*Path]()
	bigType   = reflect.TypeFor[*big.Int]()
)

// Dump writes an indented dump of the AST rooted at x, for tests and
// debugging. Nil, empty, and false fields are left out. Positions are
// written as line:column if fset is not nil, and left out otherwise.
func Dump(w io.Writer, fset *FileSet, x any) error {
	d := &dumper{fset: fset}
	d.value(reflect.ValueOf(x), 0, "")
	_, err := io.WriteString(w, d.b.String())
	return err
}

type dumper struct {
	b    strings.Builder
	fset *FileSet
}

func (d *dumper) pos(p Pos) string {
	pp := d.fset.Position(p)
	return fmt.Sprintf("%d:%d", pp.Line, pp.Column)
}

// inline returns the one-line form of v, if it has one.
func (d *dumper) inline(v reflect.Value) (string, bool) {
	switch {
	case v.Type() == identType:
		s := v.Interface().(*Ident).Name
		if d.fset != nil {
			s += " @" + d.pos(v.Interface().(*Ident).NamePos)
		}
		return s, true
	case v.Type() == pathType:
		var parts []string
		for _, id := range v.Interface().(*Path).Parts {
			parts = append(parts, id.Name)
		}
		return strings.Join(parts, "."), true
	case v.Type() == bigType:
		return v.Interface().(*big.Int).String(), true
	case v.Type() == posType:
		return d.pos(v.Interface().(Pos)), true
	}
	if s, ok := v.Interface().(fmt.Stringer); ok && v.Kind() == reflect.Int {
		return s.String(), true // operators
	}
	switch v.Kind() {
	case reflect.String:
		return fmt.Sprintf("%q", v.String()), true
	case reflect.Bool, reflect.Int, reflect.Int32:
		return fmt.Sprint(v.Interface()), true
	}
	return "", false
}

// empty reports whether a field is left out of the dump.
func (d *dumper) empty(v reflect.Value) bool {
	switch v.Kind() {
	case reflect.Pointer, reflect.Interface, reflect.Slice:
		return v.IsNil() || v.Kind() == reflect.Slice && v.Len() == 0
	case reflect.Bool:
		return !v.Bool()
	}
	return v.Type() == posType && d.fset == nil
}

// value writes v after sep, which separates it from a field label.
func (d *dumper) value(v reflect.Value, indent int, sep string) {
	for v.Kind() == reflect.Interface || v.Kind() == reflect.Pointer && v.Type() != identType && v.Type() != pathType && v.Type() != bigType {
		v = v.Elem()
	}
	if s, ok := d.inline(v); ok {
		d.b.WriteString(sep + s + "\n")
		return
	}
	switch v.Kind() {
	case reflect.Slice:
		d.b.WriteString("\n")
		for i := range v.Len() {
			d.b.WriteString(strings.Repeat("  ", indent+1) + "-")
			d.value(v.Index(i), indent+2, " ")
		}
	case reflect.Struct:
		d.b.WriteString(sep + v.Type().Name())
		if d.fset != nil {
			if n, ok := v.Addr().Interface().(Node); ok && v.Type() != spanType {
				d.b.WriteString(" @" + d.pos(n.Pos()) + "-" + d.pos(n.End()))
			}
		}
		d.b.WriteString("\n")
		d.fields(v, indent+1)
	default:
		d.b.WriteString(fmt.Sprintf("%s%v\n", sep, v.Interface()))
	}
}

func (d *dumper) fields(v reflect.Value, indent int) {
	t := v.Type()
	for i := range t.NumField() {
		f, fv := t.Field(i), v.Field(i)
		if f.Anonymous {
			if f.Type != spanType {
				d.fields(fv, indent) // DeclCommon
			}
			continue
		}
		if d.empty(fv) {
			continue
		}
		d.b.WriteString(strings.Repeat("  ", indent) + f.Name + ":")
		d.value(fv, indent, " ")
	}
}

// Inspect traverses the AST rooted at n in depth-first order. It calls f
// for each node; if f returns false, the node's children are skipped.
func Inspect(n Node, f func(Node) bool) {
	inspect(reflect.ValueOf(n), f)
}

var nodeType = reflect.TypeFor[Node]()

func inspect(v reflect.Value, f func(Node) bool) {
	switch v.Kind() {
	case reflect.Interface:
		if !v.IsNil() {
			inspect(v.Elem(), f)
		}
	case reflect.Pointer:
		if v.IsNil() || v.Type() == bigType {
			return
		}
		if v.Type().Implements(nodeType) && v.Elem().Kind() == reflect.Struct {
			if !f(v.Interface().(Node)) {
				return
			}
		}
		inspect(v.Elem(), f)
	case reflect.Slice:
		for i := range v.Len() {
			inspect(v.Index(i), f)
		}
	case reflect.Struct:
		for i := range v.NumField() {
			inspect(v.Field(i), f)
		}
	}
}
