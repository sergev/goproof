package elab

import (
	"testing"

	k "goproof/kernel"
)

// Term builders for tests, as in the kernel's tests.

func pn(parts ...string) k.Name { return k.MkName(preludePath, parts...) }

func cn(name string, ls ...*k.Level) *k.Expr {
	return k.Const(pn(splitDots(name)...), ls...)
}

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
	tProp = k.Sort(k.LZero())
	tType = k.Sort(k.LNum(1))
	tNat  = cn("Nat")
)

func bindT(kind k.ExprKind, bi k.BinderInfo, name string, ty *k.Expr, body func(x *k.Expr) *k.Expr) *k.Expr {
	x := k.NewLocal(name, bi, ty)
	if kind == k.KPi {
		return k.PiOver([]*k.Expr{x}, body(x))
	}
	return k.LamOver([]*k.Expr{x}, body(x))
}

func piT(name string, ty *k.Expr, body func(x *k.Expr) *k.Expr) *k.Expr {
	return bindT(k.KPi, k.BDefault, name, ty, body)
}

func ipiT(name string, ty *k.Expr, body func(x *k.Expr) *k.Expr) *k.Expr {
	return bindT(k.KPi, k.BImplicit, name, ty, body)
}

func lamT(name string, ty *k.Expr, body func(x *k.Expr) *k.Expr) *k.Expr {
	return bindT(k.KLam, k.BDefault, name, ty, body)
}

func arrowT(a, b *k.Expr) *k.Expr { return k.Pi("_", k.BDefault, a, k.LiftLoose(b, 0, 1)) }

func eqT(a, x, y *k.Expr) *k.Expr { return k.App(cn("Eq", k.LNum(1)), a, x, y) }

func mustT(t testing.TB, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

// testEnv returns an environment with Nat, Eq, And, and a structure.
func testEnv(t testing.TB) *k.Env {
	t.Helper()
	env := k.NewEnv()
	mustT(t, env.InitNat())
	u := k.LParam("u")
	eq := func(a, x, y *k.Expr) *k.Expr { return k.App(cn("Eq", u), a, x, y) }
	mustT(t, env.AddInductive([]string{"u"}, 2, []k.IndType{{
		Name: pn("Eq"),
		Type: ipiT("A", k.Sort(u), func(a *k.Expr) *k.Expr { return arrowT(a, arrowT(a, tProp)) }),
		Ctors: []k.Ctor{{Name: pn("Eq", "Refl"),
			Type: ipiT("A", k.Sort(u), func(a *k.Expr) *k.Expr {
				return ipiT("x", a, func(x *k.Expr) *k.Expr { return eq(a, x, x) })
			})}},
	}}))
	and := func(a, b *k.Expr) *k.Expr { return k.App(cn("And"), a, b) }
	mustT(t, env.AddInductive(nil, 2, []k.IndType{{
		Name: pn("And"),
		Type: arrowT(tProp, arrowT(tProp, tProp)),
		Ctors: []k.Ctor{{Name: pn("And", "Mk"),
			Type: ipiT("a", tProp, func(a *k.Expr) *k.Expr {
				return ipiT("b", tProp, func(b *k.Expr) *k.Expr {
					return piT("left", a, func(*k.Expr) *k.Expr {
						return piT("right", b, func(*k.Expr) *k.Expr { return and(a, b) })
					})
				})
			})}},
	}}))
	return env
}
