package kernel

import (
	"math/big"
	"testing"
)

// BenchmarkLiteralArith checks Eq.Refl at 3^200 · 7^150 == its value.
func BenchmarkLiteralArith(b *testing.B) {
	env := theoremEnv(b)
	op := func(n string, x, y *Expr) *Expr { return app(Const(natName.Append(n)), x, y) }
	lhs := op("Mul", op("Pow", NatLitU(3), NatLitU(200)), op("Pow", NatLitU(7), NatLitU(150)))
	v := new(big.Int).Mul(new(big.Int).Exp(big.NewInt(3), big.NewInt(200), nil),
		new(big.Int).Exp(big.NewInt(7), big.NewInt(150), nil))
	stmt := eq1(nat, lhs, NatLit(v))
	proof := app(cn("Eq.Refl", LNum(1)), nat, lhs)
	for b.Loop() {
		c := newChecker(env, Name{}, nil)
		if !c.isDefEq(c.infer(proof), stmt) {
			b.Fatal("not equal")
		}
	}
}

// BenchmarkDeepDelta checks d200(0) == 201, where d0 = Succ and
// d(i+1)(n) = d(i)(Succ n): 200 levels of definitions to unfold.
func BenchmarkDeepDelta(b *testing.B) {
	env := theoremEnv(b)
	const depth = 200
	if err := env.AddDefinition(nm("d0"), nil, arrow(nat, nat), succ); err != nil {
		b.Fatal(err)
	}
	for i := 1; i <= depth; i++ {
		prev := cn("d" + itoa(i-1))
		if err := env.AddDefinition(nm("d"+itoa(i)), nil, arrow(nat, nat),
			lam("n", nat, func(n *Expr) *Expr { return app(prev, app(succ, n)) })); err != nil {
			b.Fatal(err)
		}
	}
	top := app(cn("d"+itoa(depth)), zero)
	stmt := eq1(nat, top, NatLitU(depth+1))
	proof := app(cn("Eq.Refl", LNum(1)), nat, top)
	for b.Loop() {
		c := newChecker(env, Name{}, nil)
		if !c.isDefEq(c.infer(proof), stmt) {
			b.Fatal("not equal")
		}
	}
}

// BenchmarkAddComm re-checks the proof that addition is commutative.
func BenchmarkAddComm(b *testing.B) {
	env := theoremEnv(b)
	addCommProofs(b, env)
	d, _ := env.Lookup(nm("AddComm"))
	for b.Loop() {
		c := newChecker(env, Name{}, nil)
		if !c.isDefEq(c.infer(d.Value()), d.Type()) {
			b.Fatal("proof does not check")
		}
	}
}
