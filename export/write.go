// Package export writes and reads export files (.gpx): the kernel's
// records of a package and its imports, prelude included, as text
// (doc/Export.md). The reader is trusted, as gpverify uses it; the
// writer is not, since the reader reads whatever it wrote. The package
// imports only the kernel.
package export

import (
	"bufio"
	"fmt"
	"io"
	"strconv"
	"strings"

	"goproof/kernel"
)

// Header is the first line of an export.
const Header = "goproof-export 1"

// Write writes records as an export.
func Write(w io.Writer, recs []kernel.Record) error {
	x := &writer{
		w:      bufio.NewWriter(w),
		lines:  map[string]int{},
		names:  map[kernel.Name]int{},
		levels: map[*kernel.Level]int{},
		exprs:  map[*kernel.Expr]int{},
	}
	x.w.WriteString(Header + "\n")
	for _, r := range recs {
		if err := x.record(r); err != nil {
			return err
		}
	}
	return x.w.Flush()
}

// writer numbers entries. Equal entries have equal lines, so lines map to
// their numbers; the other maps save walking shared terms again.
type writer struct {
	w      *bufio.Writer
	lines  map[string]int
	names  map[kernel.Name]int
	levels map[*kernel.Level]int
	exprs  map[*kernel.Expr]int
}

// entry writes the entry item, if new, and returns its number.
func (x *writer) entry(item string) int {
	if i, ok := x.lines[item]; ok {
		return i
	}
	i := len(x.lines)
	x.lines[item] = i
	fmt.Fprintf(x.w, "%d %s\n", i, item)
	return i
}

func (x *writer) name(n kernel.Name) int {
	if i, ok := x.names[n]; ok {
		return i
	}
	parts := []string{"name", strconv.Quote(n.Pkg())}
	for _, p := range n.Parts() {
		parts = append(parts, strconv.Quote(p))
	}
	i := x.entry(strings.Join(parts, " "))
	x.names[n] = i
	return i
}

func (x *writer) level(l *kernel.Level) int {
	if i, ok := x.levels[l]; ok {
		return i
	}
	var item string
	a, b := l.Args()
	switch l.Kind() {
	case kernel.LevelZero:
		item = "zero"
	case kernel.LevelSucc:
		item = fmt.Sprintf("succ %d", x.level(a))
	case kernel.LevelMax:
		item = fmt.Sprintf("max %d %d", x.level(a), x.level(b))
	case kernel.LevelIMax:
		item = fmt.Sprintf("imax %d %d", x.level(a), x.level(b))
	case kernel.LevelParam:
		item = "param " + strconv.Quote(l.ParamName())
	}
	i := x.entry(item)
	x.levels[l] = i
	return i
}

var infos = [...]string{kernel.BDefault: "d", kernel.BImplicit: "i", kernel.BInstImplicit: "s"}

func (x *writer) expr(e *kernel.Expr) (int, error) {
	if i, ok := x.exprs[e]; ok {
		return i, nil
	}
	var item string
	sub := func(es ...*kernel.Expr) ([]int, error) {
		out := make([]int, len(es))
		for k, s := range es {
			i, err := x.expr(s)
			if err != nil {
				return nil, err
			}
			out[k] = i
		}
		return out, nil
	}
	var s []int
	var err error
	switch e.Kind() {
	case kernel.KBVar:
		item = fmt.Sprintf("bvar %d", e.Index())
	case kernel.KSort:
		item = fmt.Sprintf("sort %d", x.level(e.SortLevel()))
	case kernel.KConst:
		var b strings.Builder
		fmt.Fprintf(&b, "const %d", x.name(e.ConstName()))
		for _, l := range e.Levels() {
			fmt.Fprintf(&b, " %d", x.level(l))
		}
		item = b.String()
	case kernel.KApp:
		if s, err = sub(e.Fn(), e.Arg()); err == nil {
			item = fmt.Sprintf("app %d %d", s[0], s[1])
		}
	case kernel.KLam, kernel.KPi:
		if s, err = sub(e.Type(), e.Body()); err == nil {
			k := "lam"
			if e.Kind() == kernel.KPi {
				k = "pi"
			}
			item = fmt.Sprintf("%s %s %s %d %d", k, infos[e.Info()], strconv.Quote(e.Name()), s[0], s[1])
		}
	case kernel.KLet:
		if s, err = sub(e.Type(), e.Value(), e.Body()); err == nil {
			item = fmt.Sprintf("let %s %d %d %d", strconv.Quote(e.Name()), s[0], s[1], s[2])
		}
	case kernel.KNatLit:
		item = "nat " + e.Nat().String()
	case kernel.KStrLit:
		item = "str " + strconv.Quote(e.Str())
	case kernel.KProj:
		if s, err = sub(e.Arg()); err == nil {
			item = fmt.Sprintf("proj %d %d %d", x.name(e.ConstName()), e.Index(), s[0])
		}
	default:
		return 0, fmt.Errorf("export: a free variable in a record: %s", e.Name())
	}
	if err != nil {
		return 0, err
	}
	i := x.entry(item)
	x.exprs[e] = i
	return i, nil
}

// record writes the entries that r uses, then r.
func (x *writer) record(r kernel.Record) error {
	var line string
	switch r.Kind {
	case kernel.RecAxiom, kernel.RecDefinition, kernel.RecTheorem:
		n := x.name(r.Name)
		t, err := x.expr(r.Type)
		if err != nil {
			return err
		}
		line = fmt.Sprintf("axiom %d %d", n, t)
		if r.Kind != kernel.RecAxiom {
			v, err := x.expr(r.Value)
			if err != nil {
				return err
			}
			k := "def"
			if r.Kind == kernel.RecTheorem {
				k = "theorem"
			}
			line = fmt.Sprintf("%s %d %d %d", k, n, t, v)
		}
		line += params(r.LevelParams)
	case kernel.RecInductive:
		var b strings.Builder
		fmt.Fprintf(&b, "inductive %d %d%s", r.NumParams, len(r.Types), params(r.LevelParams))
		for _, it := range r.Types {
			t, err := x.expr(it.Type)
			if err != nil {
				return err
			}
			fmt.Fprintf(&b, "\ntype %d %d %d", x.name(it.Name), t, len(it.Ctors))
			for _, c := range it.Ctors {
				ct, err := x.expr(c.Type)
				if err != nil {
					return err
				}
				fmt.Fprintf(&b, "\nctor %d %d", x.name(c.Name), ct)
			}
		}
		line = b.String()
	case kernel.RecInitNat:
		line = "initnat"
	case kernel.RecInitString:
		line = "initstring"
	case kernel.RecQuot:
		line = "quot"
	default:
		return fmt.Errorf("export: unknown kind of record %d", r.Kind)
	}
	x.w.WriteString(line + "\n")
	return nil
}

func params(ps []string) string {
	var b strings.Builder
	for _, p := range ps {
		b.WriteString(" " + strconv.Quote(p))
	}
	return b.String()
}
