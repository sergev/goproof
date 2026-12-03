package kernel

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
)

// String prints e in the core notation of spec §8.1, for debugging and
// error messages.
func (e *Expr) String() string {
	var p printer
	p.expr(e, false)
	return p.b.String()
}

// QualifiedString prints e as String does, but with the names of
// constants qualified by their package, except those of std/prelude.
func (e *Expr) QualifiedString() string {
	p := printer{qualified: true}
	p.expr(e, false)
	return p.b.String()
}

type printer struct {
	b         strings.Builder
	names     []string // bound variable names, innermost last
	qualified bool
}

func (p *printer) str(s string) { p.b.WriteString(s) }

// fresh picks a display name for a binder that does not shadow another.
func (p *printer) fresh(name string) string {
	if name == "" || name == "_" {
		name = "x"
	}
	for slices.Contains(p.names, name) {
		name += "'"
	}
	return name
}

// expr prints e; arg is true when e is an argument of an application.
func (p *printer) expr(e *Expr, arg bool) {
	paren := arg && (e.kind == KApp || e.kind == KLam || e.kind == KPi || e.kind == KLet)
	if paren {
		p.str("(")
	}
	switch e.kind {
	case KBVar:
		if e.idx < len(p.names) {
			p.str(p.names[len(p.names)-1-e.idx])
		} else {
			p.str("#" + strconv.Itoa(e.idx))
		}
	case KFVar:
		p.str(e.name)
	case KSort:
		p.sort(e.level)
	case KConst:
		if p.qualified && e.cname.Pkg() != "std/prelude" {
			p.str(e.cname.String())
		} else {
			p.str(shortName(e.cname))
		}
		if len(e.levels) > 0 {
			ls := make([]string, len(e.levels))
			for i, l := range e.levels {
				ls[i] = l.String()
			}
			p.str("[" + strings.Join(ls, ", ") + "]")
		}
	case KApp:
		f, args := appArgs(e)
		p.expr(f, true)
		for _, a := range args {
			p.str(" ")
			p.expr(a, true)
		}
	case KLam:
		p.str("λ")
		p.binder(e)
		p.str(". ")
		p.body(e)
	case KPi:
		if !hasLooseBVar(e.body, 0) && e.binfo == BDefault {
			if k := e.ty.kind; k == KPi || k == KLam || k == KLet {
				p.expr(e.ty, true)
			} else {
				p.expr(e.ty, false)
			}
			p.str(" → ")
			p.names = append(p.names, "_")
			p.expr(e.body, false)
			p.names = p.names[:len(p.names)-1]
			break
		}
		p.str("Π")
		p.binder(e)
		p.str(". ")
		p.body(e)
	case KLet:
		name := p.fresh(e.name)
		p.str("let " + name + " : ")
		p.expr(e.ty, false)
		p.str(" := ")
		p.expr(e.val, false)
		p.str("; ")
		p.names = append(p.names, name)
		p.expr(e.body, false)
		p.names = p.names[:len(p.names)-1]
	case KNatLit:
		p.str(e.nat.String())
	case KStrLit:
		p.str(strconv.Quote(e.str))
	case KProj:
		p.expr(e.arg, true)
		p.str("." + strconv.Itoa(e.idx+1))
	}
	if paren {
		p.str(")")
	}
}

func (p *printer) binder(e *Expr) {
	open, close := "(", ")"
	switch e.binfo {
	case BImplicit:
		open, close = "{", "}"
	case BInstImplicit:
		open, close = "[", "]"
	}
	p.str(open + p.fresh(e.name) + " : ")
	p.expr(e.ty, false)
	p.str(close)
}

func (p *printer) body(e *Expr) {
	p.names = append(p.names, p.fresh(e.name))
	p.expr(e.body, false)
	p.names = p.names[:len(p.names)-1]
}

func (p *printer) sort(l *Level) {
	base, n := l.toOffset()
	switch {
	case base.kind == lZero && n == 0:
		p.str("Prop")
	case base.kind == lZero && n == 1:
		p.str("Type")
	case base.kind == lZero:
		p.str(fmt.Sprintf("Type(%d)", n-1))
	case n > 0:
		p.str("Type(" + succN(base, n-1).String() + ")")
	default:
		p.str("Sort(" + l.String() + ")")
	}
}

// shortName prints a name without its package, for readability.
func shortName(n Name) string {
	if parts := n.Parts(); len(parts) > 0 {
		return strings.Join(parts, ".")
	}
	return n.String()
}
