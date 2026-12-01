package kernel

import "math/big"

// Names of the natural numbers and Booleans built into the kernel. The
// kernel declares them itself (InitNat), so that literal arithmetic is
// guaranteed to agree with the definitions.
var (
	natName   = MkName("std/prelude", "Nat")
	natZero   = natName.Append("Zero")
	natSucc   = natName.Append("Succ")
	boolName  = MkName("std/prelude", "Bool")
	boolFalse = boolName.Append("false")
	boolTrue  = boolName.Append("true")
)

// natBinOps maps the binary operations on Nat to their computation on
// literals. Each must agree with the kernel's definition of the operation.
var natBinOps = map[Name]func(a, b *big.Int) *Expr{
	natName.Append("Add"): func(a, b *big.Int) *Expr { return NatLit(new(big.Int).Add(a, b)) },
	natName.Append("Sub"): func(a, b *big.Int) *Expr {
		if a.Cmp(b) <= 0 {
			return NatLitU(0)
		}
		return NatLit(new(big.Int).Sub(a, b))
	},
	natName.Append("Mul"): func(a, b *big.Int) *Expr { return NatLit(new(big.Int).Mul(a, b)) },
	natName.Append("Div"): func(a, b *big.Int) *Expr {
		if b.Sign() == 0 {
			return NatLitU(0)
		}
		return NatLit(new(big.Int).Quo(a, b))
	},
	natName.Append("Mod"): func(a, b *big.Int) *Expr {
		if b.Sign() == 0 {
			return NatLit(a)
		}
		return NatLit(new(big.Int).Rem(a, b))
	},
	natName.Append("Pow"): func(a, b *big.Int) *Expr { return NatLit(new(big.Int).Exp(a, b, nil)) },
	natName.Append("Beq"): func(a, b *big.Int) *Expr { return boolLit(a.Cmp(b) == 0) },
	natName.Append("Ble"): func(a, b *big.Int) *Expr { return boolLit(a.Cmp(b) <= 0) },
}

func boolLit(b bool) *Expr {
	if b {
		return Const(boolTrue)
	}
	return Const(boolFalse)
}

// reduceNat computes Succ and the binary operations on literal arguments,
// or returns nil.
func (c *checker) reduceNat(e *Expr) *Expr {
	if !c.env.natReady || e.kind != KApp {
		return nil
	}
	f, args := appArgs(e)
	if f.kind != KConst {
		return nil
	}
	if f.cname == natSucc && len(args) == 1 {
		if a := c.whnf(args[0]); a.kind == KNatLit {
			return NatLit(new(big.Int).Add(a.nat, big.NewInt(1)))
		}
		return nil
	}
	op, ok := natBinOps[f.cname]
	if !ok || len(args) != 2 {
		return nil
	}
	a := c.whnf(args[0])
	if a.kind != KNatLit {
		return nil
	}
	b := c.whnf(args[1])
	if b.kind != KNatLit {
		return nil
	}
	return op(a.nat, b.nat)
}

// natLitToCtor returns the constructor form of a literal: Zero, or Succ
// applied to the predecessor literal.
func natLitToCtor(e *Expr) *Expr {
	if e.nat.Sign() == 0 {
		return Const(natZero)
	}
	return App(Const(natSucc), NatLit(new(big.Int).Sub(e.nat, big.NewInt(1))))
}
