package elab

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"
	"unicode/utf8"

	"goproof/kernel"
)

// preludePath is the import path of the prelude (spec §6.13).
const preludePath = "std/prelude"

// Printer prints core terms in Goproof syntax, for messages and
// directives.
type Printer struct {
	Env      *kernel.Env
	Pkg      string                       // the current package: its names are unqualified
	Explicit bool                         // print implicit arguments
	EqType   bool                         // print == as Eq[A](a, b)
	Levels   bool                         // print the universe levels of constants
	Nested   map[kernel.Name]*kernel.Expr // auxiliary types, printed as what they stand for

	taken map[string]int // names in scope or used, by count
}

// Precedences, as in the parser (spec §5.7). Function types and
// quantifiers are below every binary operator.
const (
	precFunc  = -1
	precIff   = 0
	precArrow = 1
	precOr    = 2
	precAnd   = 3
	precCmp   = 4
	precAdd   = 5
	precMul   = 6
	precUnary = 7
	precPow   = 8
	precAtom  = 9
)

type assoc uint8

const (
	left assoc = iota
	right
	none
)

// binop describes a prelude constant printed as a binary operator.
type binop struct {
	op    string
	prec  int
	assoc assoc
	nargs int // arguments of the constant; the last two are the operands
}

var binops = map[string]binop{
	"Eq":      {"==", precCmp, none, 3},
	"And":     {"&&", precAnd, right, 2},
	"Or":      {"||", precOr, right, 2},
	"Iff":     {"<->", precIff, none, 2},
	"Nat.Add": {"+", precAdd, left, 2},
	"Nat.Sub": {"-", precAdd, left, 2},
	"Nat.Mul": {"*", precMul, left, 2},
	"Nat.Div": {"/", precMul, left, 2},
	"Nat.Mod": {"%", precMul, left, 2},
	"Nat.Pow": {"^", precPow, right, 2},
	// Class members: the type and the instance come first.
	"Add.add": {"+", precAdd, left, 4},
	"Sub.sub": {"-", precAdd, left, 4},
	"Mul.mul": {"*", precMul, left, 4},
	"Div.div": {"/", precMul, left, 4},
	"Mod.mod": {"%", precMul, left, 4},
	"Pow.pow": {"^", precPow, right, 4},
	"LT.lt":   {"<", precCmp, none, 4},
	"LE.le":   {"<=", precCmp, none, 4},
	// The bitwise operators, at Go's precedences.
	"BitAnd.bitAnd":         {"&", precMul, left, 4},
	"ShiftLeft.shiftLeft":   {"<<", precMul, left, 4},
	"ShiftRight.shiftRight": {">>", precMul, left, 4},
	"BitOr.bitOr":           {"|", precAdd, left, 4},
	"BitXor.bitXor":         {"~", precAdd, left, 4},
}

// String returns e in Goproof syntax.
func (p *Printer) String(e *kernel.Expr) string {
	var b strings.Builder
	p.taken = map[string]int{}
	p.collect(e)
	p.expr(&b, e, precFunc)
	return b.String()
}

// Level returns l in Goproof syntax.
func (p *Printer) Level(l *kernel.Level) string {
	base, n := l.Offset()
	var s string
	switch base.Kind() {
	case kernel.LevelZero:
		return strconv.Itoa(n)
	case kernel.LevelParam:
		s = base.ParamName()
		if strings.HasPrefix(s, "?") {
			s, _, _ = strings.Cut(s, ".") // a level metavariable ?u.N
		}
	case kernel.LevelMax, kernel.LevelIMax:
		a, b := base.Args()
		f := "max"
		if base.Kind() == kernel.LevelIMax {
			f = "imax"
		}
		s = f + "(" + p.Level(a) + ", " + p.Level(b) + ")"
	}
	if n > 0 {
		s += " + " + strconv.Itoa(n)
	}
	return s
}

// collect marks the names of free variables and constants of e as taken,
// so that binders do not capture them.
func (p *Printer) collect(e *kernel.Expr) {
	switch e.Kind() {
	case kernel.KFVar:
		p.taken[e.Name()]++
	case kernel.KConst:
		p.taken[strings.SplitN(p.constName(e.ConstName()), ".", 2)[0]]++
	case kernel.KApp:
		p.collect(e.Fn())
		p.collect(e.Arg())
	case kernel.KLam, kernel.KPi:
		p.collect(e.Type())
		p.collect(e.Body())
	case kernel.KLet:
		p.collect(e.Type())
		p.collect(e.Value())
		p.collect(e.Body())
	case kernel.KProj:
		p.collect(e.Arg())
	}
}

// constName returns the name of a constant as source code would write it.
func (p *Printer) constName(n kernel.Name) string {
	s := strings.Join(n.Parts(), ".")
	if pkg := n.Pkg(); pkg != "" && pkg != p.Pkg && pkg != preludePath {
		s = pkg[strings.LastIndexByte(pkg, '/')+1:] + "." + s
	}
	return s
}

// shortName returns the name of a prelude constant, or "".
func shortName(e *kernel.Expr) string {
	if e.Kind() != kernel.KConst || e.ConstName().Pkg() != preludePath {
		return ""
	}
	return strings.Join(e.ConstName().Parts(), ".")
}

// bind introduces a binder name, renamed if it would capture another.
func (p *Printer) bind(name string, used bool) string {
	if name == "" || name == "_" {
		if !used {
			return "_"
		}
		name = "x"
	}
	if p.taken[name] > 0 {
		for i := 1; ; i++ {
			s := name + strconv.Itoa(i)
			if p.taken[s] == 0 {
				name = s
				break
			}
		}
	}
	p.taken[name]++
	return name
}

func (p *Printer) unbind(names []string) {
	for _, n := range names {
		p.taken[n]--
	}
}

func paren(b *strings.Builder, need bool, f func()) {
	if need {
		b.WriteByte('(')
	}
	f()
	if need {
		b.WriteByte(')')
	}
}

func (p *Printer) expr(b *strings.Builder, e *kernel.Expr, prec int) {
	e = p.unnest(e)
	switch e.Kind() {
	case kernel.KBVar:
		fmt.Fprintf(b, "#%d", e.Index()) // a loose variable: a bug elsewhere
	case kernel.KFVar:
		b.WriteString(e.Name())
	case kernel.KSort:
		p.sort(b, e.SortLevel())
	case kernel.KConst:
		b.WriteString(p.constName(e.ConstName()))
		if ls := e.Levels(); p.Levels && len(ls) > 0 && p.Env != nil {
			if d, ok := p.Env.Lookup(e.ConstName()); ok && len(d.LevelParams()) == len(ls) {
				var parts []string
				for i, n := range d.LevelParams() {
					parts = append(parts, n+": "+p.Level(ls[i]))
				}
				b.WriteString("[" + strings.Join(parts, ", ") + "]")
			}
		}
	case kernel.KNatLit:
		b.WriteString(e.Nat().String())
	case kernel.KStrLit:
		b.WriteString(strconv.Quote(e.Str()))
	case kernel.KProj:
		p.expr(b, e.Arg(), precAtom)
		b.WriteString("." + p.fieldName(e.ConstName(), e.Index()))
	case kernel.KApp:
		p.app(b, e, prec)
	case kernel.KLam:
		p.lam(b, e)
	case kernel.KPi:
		p.pi(b, e, prec)
	case kernel.KLet:
		b.WriteString("func() { ")
		p.let(b, e)
		b.WriteString(" }")
	}
}

func (p *Printer) sort(b *strings.Builder, l *kernel.Level) {
	base, n := l.Offset()
	switch {
	case base.Kind() == kernel.LevelZero && n == 0:
		b.WriteString("Prop")
	case base.Kind() == kernel.LevelZero && n == 1:
		b.WriteString("Type")
	case n > 0:
		b.WriteString("Type(" + p.Level(succN(base, n-1)) + ")")
	default:
		b.WriteString("Sort(" + p.Level(l) + ")")
	}
}

func succN(l *kernel.Level, n int) *kernel.Level {
	for range n {
		l = kernel.LSucc(l)
	}
	return l
}

// fieldName returns the name of field i of structure s.
func (p *Printer) fieldName(s kernel.Name, i int) string {
	if p.Env != nil {
		if d, ok := p.Env.Lookup(s); ok {
			if ii, ok := d.Inductive(); ok && len(ii.Ctors) == 1 {
				c, _ := p.Env.Lookup(ii.Ctors[0])
				t := c.Type()
				for range ii.NumParams + i {
					if t.Kind() != kernel.KPi {
						break
					}
					t = t.Body()
				}
				if t.Kind() == kernel.KPi && t.Name() != "" && t.Name() != "_" {
					return t.Name()
				}
			}
		}
	}
	return strconv.Itoa(i + 1)
}

// unnest replaces an auxiliary type of a nested inductive type by the
// occurrence it stands for.
func (p *Printer) unnest(e *kernel.Expr) *kernel.Expr {
	f, args := kernel.AppArgs(e)
	if f.Kind() != kernel.KConst || p.Nested == nil {
		return e
	}
	occ := p.Nested[f.ConstName()]
	if occ == nil {
		return e
	}
	np := 0
	for t := occ; t.Kind() == kernel.KLam; t = t.Body() {
		np++
	}
	if len(args) < np {
		return e
	}
	o := kernel.InstantiateLevelParams(occ, nestedLevels(p.Env, f.ConstName()), f.Levels())
	return kernel.App(headBeta(o, args[:np]), args[np:]...)
}

// nestedLevels returns the level parameters of an auxiliary type.
func nestedLevels(env *kernel.Env, n kernel.Name) []string {
	if env == nil {
		return nil
	}
	d, _ := env.Lookup(n)
	return d.LevelParams()
}

func (p *Printer) app(b *strings.Builder, e *kernel.Expr, prec int) {
	f, args := kernel.AppArgs(e)
	name := shortName(f)
	// a <= b is Nat.Ble(a, b) == true, and a < b is Nat.Ble(a + 1, b) == true.
	if p.EqType && name == "Eq" {
		name = ""
	}
	if name == "Eq" && len(args) == 3 && shortName(args[2]) == "Bool.true" {
		if g, xs := kernel.AppArgs(args[1]); shortName(g) == "Nat.Ble" && len(xs) == 2 {
			op := binop{"<=", precCmp, none, 2}
			a := xs[0]
			if h, ys := kernel.AppArgs(a); shortName(h) == "Nat.Add" && len(ys) == 2 &&
				ys[1].Kind() == kernel.KNatLit && ys[1].Nat().Cmp(big.NewInt(1)) == 0 {
				op.op, a = "<", ys[0]
			}
			p.binary(b, op, a, xs[1], prec)
			return
		}
	}
	if op, ok := binops[name]; ok && len(args) == op.nargs {
		x, y := args[op.nargs-2], args[op.nargs-1]
		p.binary(b, op, x, y, prec)
		return
	}
	switch {
	case name == "OfNat.ofNat" && len(args) == 3 && args[2].Kind() == kernel.KNatLit:
		b.WriteString(args[2].Nat().String())
		return
	case (name == "Ite" || name == "Dite") && len(args) == 5:
		paren(b, prec > precFunc, func() { p.ite(b, name, args) })
		return
	case name == "decide" && len(args) == 2:
		b.WriteString("decide(")
		p.expr(b, args[0], precFunc)
		b.WriteByte(')')
		return
	case name == "Index.index" && len(args) == 6:
		p.expr(b, args[4], precAtom)
		b.WriteByte('[')
		p.expr(b, args[5], precFunc)
		b.WriteByte(']')
		return
	case name == "Coe.coe" && len(args) == 4:
		p.expr(b, args[1], precAtom)
		b.WriteByte('(')
		p.expr(b, args[3], precFunc)
		b.WriteByte(')')
		return
	case name == "Complement.complement" && len(args) == 3:
		paren(b, prec > precUnary, func() {
			b.WriteByte('~')
			p.expr(b, args[2], precUnary)
		})
		return
	case name == "Neg.neg" && len(args) == 3:
		paren(b, prec > precUnary, func() {
			b.WriteByte('-')
			p.expr(b, args[2], precUnary)
		})
		return
	case name == "Not" && len(args) == 1:
		if g, xs := kernel.AppArgs(args[0]); shortName(g) == "Eq" && len(xs) == 3 {
			p.binary(b, binop{"!=", precCmp, none, 3}, xs[1], xs[2], prec)
			return
		}
		paren(b, prec > precUnary, func() {
			b.WriteByte('!')
			p.expr(b, args[0], precUnary)
		})
		return
	case name == "Exists" && len(args) == 2 && args[1].Kind() == kernel.KLam:
		paren(b, prec > precFunc, func() {
			b.WriteString("exists")
			body := p.binders(b, args[1], kernel.KLam, false)
			b.WriteByte(' ')
			p.expr(b, body.e, precFunc)
			p.unbind(body.names)
		})
		return
	case name == "Char.OfNat" && len(args) == 1 && args[0].Kind() == kernel.KNatLit:
		if n := args[0].Nat(); n.IsInt64() && utf8.ValidRune(rune(n.Int64())) {
			b.WriteString(strconv.QuoteRune(rune(n.Int64())))
			return
		}
	}
	p.expr(b, f, precAtom)
	infos := p.binderInfos(f, len(args))
	explicit := p.Explicit || p.isType(f)
	for i := 0; i < len(args); {
		implicit := infos[i] != kernel.BDefault
		j := i
		for j < len(args) && (infos[j] != kernel.BDefault) == implicit {
			j++
		}
		if implicit && !explicit {
			i = j
			continue
		}
		open, close := "(", ")"
		if implicit {
			open, close = "[", "]"
		}
		b.WriteString(open)
		for k := i; k < j; k++ {
			if k > i {
				b.WriteString(", ")
			}
			p.expr(b, args[k], precFunc)
		}
		b.WriteString(close)
		i = j
	}
}

// isType reports whether f is an inductive type, whose bracket arguments
// are always printed, as in List[Nat].
func (p *Printer) isType(f *kernel.Expr) bool {
	if f.Kind() != kernel.KConst || p.Env == nil {
		return false
	}
	d, ok := p.Env.Lookup(f.ConstName())
	return ok && d.Kind() == kernel.DInduct
}

// binderInfos returns the binder info of the first n parameters of f.
func (p *Printer) binderInfos(f *kernel.Expr, n int) []kernel.BinderInfo {
	out := make([]kernel.BinderInfo, n)
	var t *kernel.Expr
	switch f.Kind() {
	case kernel.KConst:
		if p.Env != nil {
			if d, ok := p.Env.Lookup(f.ConstName()); ok {
				t = d.Type()
			}
		}
	case kernel.KFVar:
		t = f.Type()
	case kernel.KLam:
		t = f
	}
	for i := range out {
		if t == nil || (t.Kind() != kernel.KPi && t.Kind() != kernel.KLam) {
			break
		}
		out[i] = t.Info()
		t = t.Body()
	}
	return out
}

func (p *Printer) binary(b *strings.Builder, op binop, x, y *kernel.Expr, prec int) {
	lp, rp := op.prec+1, op.prec+1
	switch op.assoc {
	case left:
		lp = op.prec
	case right:
		rp = op.prec
	}
	if op.op == "^" {
		lp, rp = precAtom, precUnary
	}
	paren(b, prec > op.prec, func() {
		p.expr(b, x, lp)
		if op.prec >= precMul {
			b.WriteString(op.op)
		} else {
			b.WriteString(" " + op.op + " ")
		}
		p.expr(b, y, rp)
	})
}

// opened is a run of binders opened for printing.
type opened struct {
	names []string
	e     *kernel.Expr // the rest, with the binders instantiated
}

// binders prints a run of binders of kind k as a signature: implicit ones
// in brackets, then explicit ones in parentheses. With arrows set, a Pi
// run stops before a non-dependent explicit binder.
func (p *Printer) binders(b *strings.Builder, e *kernel.Expr, k kernel.ExprKind, arrows bool) opened {
	type param struct {
		name string
		ty   string
	}
	var res opened
	var implicit, explicit []param
	for e.Kind() == k {
		bi := e.Info()
		if bi != kernel.BDefault && len(explicit) > 0 {
			break
		}
		used := e.Body().HasLooseBVar(0)
		if arrows && bi == kernel.BDefault && !used {
			break
		}
		ty := p.String1(e.Type())
		name := p.bind(e.Name(), used || bi != kernel.BDefault)
		res.names = append(res.names, name)
		x := kernel.NewLocal(name, bi, e.Type())
		if bi == kernel.BDefault {
			explicit = append(explicit, param{name, ty})
		} else {
			implicit = append(implicit, param{name, ty})
		}
		e = kernel.Instantiate(e.Body(), x)
	}
	list := func(ps []param) {
		for i, q := range ps {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(q.name)
			if i+1 == len(ps) || ps[i+1].ty != q.ty {
				b.WriteString(" " + q.ty)
			}
		}
	}
	if len(implicit) > 0 {
		b.WriteByte('[')
		list(implicit)
		b.WriteByte(']')
	}
	b.WriteByte('(')
	list(explicit)
	b.WriteByte(')')
	res.e = e
	return res
}

// String1 prints a subterm, keeping the names taken by enclosing binders.
func (p *Printer) String1(e *kernel.Expr) string {
	var b strings.Builder
	p.expr(&b, e, precFunc)
	return b.String()
}

func (p *Printer) pi(b *strings.Builder, e *kernel.Expr, prec int) {
	if e.Info() == kernel.BDefault && !e.Body().HasLooseBVar(0) {
		paren(b, prec > precArrow, func() {
			p.expr(b, e.Type(), precArrow+1)
			b.WriteString(" -> ")
			// The body does not mention the binder.
			p.expr(b, kernel.Instantiate(e.Body(), kernel.NewLocal("_", 0, e.Type())), precArrow)
		})
		return
	}
	paren(b, prec > precFunc, func() {
		b.WriteString("func")
		r := p.binders(b, e, kernel.KPi, true)
		b.WriteByte(' ')
		p.expr(b, r.e, precFunc)
		p.unbind(r.names)
	})
}

func (p *Printer) lam(b *strings.Builder, e *kernel.Expr) {
	b.WriteString("func")
	r := p.binders(b, e, kernel.KLam, false)
	b.WriteString(" { ")
	if r.e.Kind() == kernel.KLet {
		p.let(b, r.e)
	} else {
		p.expr(b, r.e, precFunc)
	}
	b.WriteString(" }")
	p.unbind(r.names)
}

// let prints a chain of lets as a block body.
func (p *Printer) let(b *strings.Builder, e *kernel.Expr) {
	var names []string
	for e.Kind() == kernel.KLet {
		val := p.String1(e.Value())
		name := p.bind(e.Name(), true)
		names = append(names, name)
		fmt.Fprintf(b, "var %s %s = %s; ", name, p.String1(e.Type()), val)
		e = kernel.Instantiate(e.Body(), kernel.NewLocal(name, 0, e.Type()))
	}
	p.expr(b, e, precFunc)
	p.unbind(names)
}

// ite prints Ite(A, c, inst, t, e) or Dite(A, c, inst, λh. t, λh. e) as
// if, with else if for a nested one.
func (p *Printer) ite(b *strings.Builder, name string, args []*kernel.Expr) {
	branch := func(x *kernel.Expr) {
		b.WriteString(" { ")
		if name == "Dite" && x.Kind() == kernel.KLam {
			n := p.bind(x.Name(), true)
			p.expr(b, kernel.Instantiate(x.Body(), kernel.NewLocal(n, 0, x.Type())), precFunc)
			p.unbind([]string{n})
		} else {
			p.expr(b, x, precFunc)
		}
		b.WriteString(" }")
	}
	b.WriteString("if ")
	if name == "Dite" && args[3].Kind() == kernel.KLam {
		b.WriteString(args[3].Name() + " := ")
	}
	p.expr(b, args[1], precFunc)
	branch(args[3])
	b.WriteString(" else")
	if f, xs := kernel.AppArgs(args[4]); (shortName(f) == "Ite" || shortName(f) == "Dite") && len(xs) == 5 && name == "Ite" {
		b.WriteByte(' ')
		p.ite(b, shortName(f), xs)
		return
	}
	branch(args[4])
}
