package kernel

// A small DSL for building core terms by hand in tests. Binders are written
// with Go closures, so terms read with names instead of de Bruijn indices:
//
//	pi("n", nat, func(n *Expr) *Expr { return eq(nat, app(add, n, zero), n) })

const prelude = "std/prelude"

// nm returns a name in the test prelude.
func nm(parts ...string) Name { return MkName(prelude, parts...) }

// cn returns a prelude constant.
func cn(name string, ls ...*Level) *Expr { return Const(nm(splitDots(name)...), ls...) }

func splitDots(s string) []string {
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
	prop = Sort(LZero())
	typ  = Sort(LNum(1))
)

func sortL(l *Level) *Expr { return Sort(l) }

func app(f *Expr, args ...*Expr) *Expr { return App(f, args...) }

func bind(k ExprKind, bi BinderInfo, name string, ty *Expr, body func(x *Expr) *Expr) *Expr {
	x := NewFVar(name, ty)
	return binder(k, name, bi, ty, abstractFVars(body(x), []*Expr{x}))
}

func pi(name string, ty *Expr, body func(x *Expr) *Expr) *Expr {
	return bind(KPi, BDefault, name, ty, body)
}

func ipi(name string, ty *Expr, body func(x *Expr) *Expr) *Expr {
	return bind(KPi, BImplicit, name, ty, body)
}

func lam(name string, ty *Expr, body func(x *Expr) *Expr) *Expr {
	return bind(KLam, BDefault, name, ty, body)
}

func ilam(name string, ty *Expr, body func(x *Expr) *Expr) *Expr {
	return bind(KLam, BImplicit, name, ty, body)
}

// arrow returns the non-dependent function type a → b.
func arrow(a, b *Expr) *Expr { return Pi("_", BDefault, a, liftLoose(b, 0, 1)) }

func let(name string, ty, val *Expr, body func(x *Expr) *Expr) *Expr {
	x := NewFVar(name, ty)
	return Let(name, ty, val, abstractFVars(body(x), []*Expr{x}))
}

// Prelude constants used throughout the tests.
var (
	nat    = cn("Nat")
	zero   = cn("Nat.Zero")
	succ   = cn("Nat.Succ")
	bool_  = cn("Bool")
	true_  = cn("True")
	false_ = cn("False")
)

func eq(a, x, y *Expr, l *Level) *Expr { return app(cn("Eq", l), a, x, y) }
func and(a, b *Expr) *Expr             { return app(cn("And"), a, b) }
func or(a, b *Expr) *Expr              { return app(cn("Or"), a, b) }
