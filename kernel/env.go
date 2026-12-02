package kernel

import (
	"fmt"
	"slices"
	"strings"
)

// DeclKind is the kind of a declaration (spec §8.2).
type DeclKind uint8

const (
	DAxiom DeclKind = iota
	DDef
	DThm
	DInduct // a type of an inductive group
	DCtor   // a constructor
	DRec    // an eliminator
	DQuot   // a quotient primitive
)

// Decl is a declaration of the environment.
type Decl struct {
	kind    DeclKind
	name    Name
	lparams []string
	ty      *Expr
	val     *Expr // DDef, DThm
	height  int   // DDef: 1 + the largest height of definitions in val

	ind  *indInfo  // DInduct
	ctor *ctorInfo // DCtor
	rec  *recInfo  // DRec
	quot quotKind  // DQuot
}

func (d *Decl) Kind() DeclKind        { return d.kind }
func (d *Decl) Name() Name            { return d.name }
func (d *Decl) LevelParams() []string { return slices.Clone(d.lparams) }
func (d *Decl) Type() *Expr           { return d.ty }
func (d *Decl) Value() *Expr          { return d.val }

// Filled in by later parts of the kernel.
type quotKind uint8

// Env is the environment: the declarations checked so far. The only way to
// add a declaration is through the Add methods, which check it first.
type Env struct {
	decls    map[Name]*Decl
	natReady bool // InitNat has run
	strReady bool // InitString has run
	records  []Record
	tail     []tailRecord // removed by the last Truncate, for Readd

	interrupt func() error // see SetInterrupt
}

// SetInterrupt sets a function that checking calls every interruptPeriod
// steps of whnfCore, whnf, and isDefEq; when it returns an error, the
// check fails with it. It only makes checks fail, never succeed. nil
// removes it.
func (env *Env) SetInterrupt(f func() error) { env.interrupt = f }

// NewEnv returns an empty environment.
func NewEnv() *Env {
	return &Env{decls: map[Name]*Decl{}}
}

// Lookup returns the declaration named n.
func (env *Env) Lookup(n Name) (*Decl, bool) {
	d, ok := env.decls[n]
	return d, ok
}

// Error is a declaration rejected by the kernel.
type Error struct {
	Decl     Name   // the declaration being checked
	Msg      string // what is wrong
	Term     *Expr  // the offending term, or nil
	Expected *Expr  // for type mismatches
	Actual   *Expr
	Cause    error // the interrupt's error, if the check was interrupted
}

// Unwrap returns the interrupt's error, so that errors.Is finds it.
func (e *Error) Unwrap() error { return e.Cause }

func (e *Error) Error() string {
	var b strings.Builder
	if !e.Decl.IsAnon() {
		b.WriteString(e.Decl.String() + ": ")
	}
	b.WriteString(e.Msg)
	if e.Term != nil {
		b.WriteString("\n  term:     " + e.Term.String())
	}
	if e.Expected != nil {
		b.WriteString("\n  expected: " + e.Expected.String())
	}
	if e.Actual != nil {
		b.WriteString("\n  actual:   " + e.Actual.String())
	}
	return b.String()
}

// catch turns a kernel failure raised with panic(*Error) into an error.
// Other panics are bugs and propagate.
func catch(err *error) {
	if r := recover(); r != nil {
		ke, ok := r.(*Error)
		if !ok {
			panic(r)
		}
		*err = ke
	}
}

// checkHeader checks what every declaration needs: a fresh name, distinct
// level parameters, and a closed type that is a type. It returns a checker
// for the declaration.
func (env *Env) checkHeader(n Name, lparams []string, ty *Expr) *checker {
	c := newChecker(env, n, lparams)
	if n.IsAnon() {
		c.fail("anonymous declaration", nil)
	}
	if _, ok := env.decls[n]; ok {
		c.fail("already declared", nil)
	}
	for i, p := range lparams {
		if slices.Contains(lparams[:i], p) {
			c.fail("duplicate level parameter "+p, nil)
		}
	}
	c.checkClosed(ty)
	c.ensureSort(c.infer(ty), ty)
	return c
}

// AddAxiom adds an axiom: a constant with a type and no value.
func (env *Env) AddAxiom(n Name, lparams []string, ty *Expr) (err error) {
	env.tail = nil
	defer catch(&err)
	env.checkHeader(n, lparams, ty)
	env.decls[n] = &Decl{kind: DAxiom, name: n, lparams: lparams, ty: ty}
	env.record(Record{Kind: RecAxiom, Name: n, LevelParams: lparams, Type: ty})
	return nil
}

// AddDefinition adds a definition. Its value must not refer to itself:
// recursion reaches the kernel compiled to eliminators (spec §8.6).
func (env *Env) AddDefinition(n Name, lparams []string, ty, val *Expr) (err error) {
	env.tail = nil
	defer catch(&err)
	c := env.checkHeader(n, lparams, ty)
	c.checkValue(ty, val)
	env.decls[n] = &Decl{kind: DDef, name: n, lparams: lparams, ty: ty, val: val, height: env.height(val)}
	env.record(Record{Kind: RecDefinition, Name: n, LevelParams: lparams, Type: ty, Value: val})
	return nil
}

// AddTheorem adds a theorem. Its type must be a proposition.
func (env *Env) AddTheorem(n Name, lparams []string, ty, val *Expr) (err error) {
	env.tail = nil
	defer catch(&err)
	c := env.checkHeader(n, lparams, ty)
	if l := c.ensureSort(c.infer(ty), ty); !levelEquiv(l, LZero()) {
		c.fail("theorem statement is not a proposition", ty)
	}
	c.checkValue(ty, val)
	env.decls[n] = &Decl{kind: DThm, name: n, lparams: lparams, ty: ty, val: val}
	env.record(Record{Kind: RecTheorem, Name: n, LevelParams: lparams, Type: ty, Value: val})
	return nil
}

// height returns 1 + the largest height of the definitions used in e.
func (env *Env) height(e *Expr) int {
	h := 0
	forEachConst(e, func(n Name) {
		if d := env.decls[n]; d != nil && d.kind == DDef {
			h = max(h, d.height)
		}
	})
	return h + 1
}

// forEachConst calls f for every constant name in e.
func forEachConst(e *Expr, f func(Name)) {
	replace(e, func(e *Expr, _ int) (*Expr, bool) {
		if e.kind == KConst {
			f(e.cname)
			return e, true
		}
		return nil, false
	})
}

func (c *checker) checkClosed(e *Expr) {
	if e.looseRange > 0 {
		c.fail("loose bound variable", e)
	}
	if e.hasFVar {
		c.fail("free variable", e)
	}
}

func (c *checker) checkValue(ty, val *Expr) {
	c.checkClosed(val)
	if vt := c.infer(val); !c.isDefEq(vt, ty) {
		c.failMismatch("value has the wrong type", val, ty, vt)
	}
}

func (c *checker) fail(msg string, term *Expr) {
	panic(&Error{Decl: c.decl, Msg: msg, Term: term})
}

func (c *checker) failMismatch(msg string, term, expected, actual *Expr) {
	panic(&Error{Decl: c.decl, Msg: msg, Term: term, Expected: expected, Actual: actual})
}

func (c *checker) failf(term *Expr, format string, args ...any) {
	c.fail(fmt.Sprintf(format, args...), term)
}
