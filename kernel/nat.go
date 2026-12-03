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
	natName.Append("Pow"): func(a, b *big.Int) *Expr {
		// Like Lean, compute only moderate powers; others stay unreduced.
		if b.Cmp(maxPowExponent) > 0 {
			return nil
		}
		return NatLit(new(big.Int).Exp(a, b, nil))
	},
	natName.Append("Beq"): func(a, b *big.Int) *Expr { return boolLit(a.Cmp(b) == 0) },
	natName.Append("Ble"): func(a, b *big.Int) *Expr { return boolLit(a.Cmp(b) <= 0) },
}

var maxPowExponent = big.NewInt(1 << 24)

func boolLit(b bool) *Expr {
	if b {
		return Const(boolTrue)
	}
	return Const(boolFalse)
}

// reduceNat computes Succ and the binary operations on literal arguments,
// or returns nil.
func (c *checker) reduceNat(e *Expr) *Expr {
	if !c.env.natReady || c.noNatOps || e.kind != KApp {
		return nil
	}
	f, args := appArgs(e)
	if f.kind != KConst {
		return nil
	}
	if f.cname == natSucc && len(args) == 1 {
		if a := c.natValue(args[0]); a != nil {
			return NatLit(new(big.Int).Add(a, big.NewInt(1)))
		}
		return nil
	}
	op, ok := natBinOps[f.cname]
	if !ok || len(args) != 2 {
		return nil
	}
	a := c.natValue(args[0])
	if a == nil {
		return nil
	}
	b := c.natValue(args[1])
	if b == nil {
		return nil
	}
	return op(a, b)
}

var bigZero = new(big.Int)

// natValue returns the value of e if it reduces to a literal or to Zero.
func (c *checker) natValue(e *Expr) *big.Int {
	e = c.whnf(e)
	switch {
	case e.kind == KNatLit:
		return e.nat
	case e.kind == KConst && e.cname == natZero:
		return bigZero
	}
	return nil
}

// natLitToCtor returns the constructor form of a literal: Zero, or Succ
// applied to the predecessor literal.
func natLitToCtor(e *Expr) *Expr {
	if e.nat.Sign() == 0 {
		return Const(natZero)
	}
	return App(Const(natSucc), NatLit(new(big.Int).Sub(e.nat, big.NewInt(1))))
}

// InitNat declares Bool, Nat, and the operations on Nat that the kernel
// computes on literals, then enables natural number literals. The
// operations are ordinary definitions by Nat.Rec, checked like any other,
// and literal arithmetic agrees with them (spec §8.3). It comes first, and
// leaves one record, RecInitNat, for all it declares.
func (env *Env) InitNat() (err error) {
	env.tail = nil
	if env.natReady {
		return &Error{Msg: "Nat is already initialized"}
	}
	if len(env.records) > 0 || len(env.decls) > 0 {
		return &Error{Msg: "Nat must be initialized first"}
	}
	defer func() {
		if err != nil {
			env.Truncate(0)
			env.tail = nil
		}
	}()
	typ := Sort(LNum(1))
	boolT := Const(boolName)
	if err := env.AddInductive(nil, 0, []IndType{{boolName, typ, []Ctor{
		{boolFalse, boolT}, {boolTrue, boolT},
	}}}); err != nil {
		return err
	}
	nat := Const(natName)
	if err := env.AddInductive(nil, 0, []IndType{{natName, typ, []Ctor{
		{natZero, nat}, {natSucc, arrowK(nat, nat)},
	}}}); err != nil {
		return err
	}
	for _, d := range natDefs() {
		if err := env.AddDefinition(d.name, nil, d.ty, d.val); err != nil {
			return err
		}
	}
	env.natReady = true
	env.records = env.records[:0]
	env.record(Record{Kind: RecInitNat})
	return nil
}

type natDef struct {
	name    Name
	ty, val *Expr
}

func lamK(name string, ty *Expr, body func(x *Expr) *Expr) *Expr {
	x := NewFVar(name, ty)
	return lamOver([]*Expr{x}, body(x))
}

func arrowK(a, b *Expr) *Expr { return Pi("_", BDefault, a, liftLoose(b, 0, 1)) }

// natDefs returns the definitions of the operations on Nat.
func natDefs() []natDef {
	nat, boolT := Const(natName), Const(boolName)
	zero, succ := Const(natZero), Const(natSucc)
	n2n := arrowK(nat, nat)
	bin := arrowK(nat, n2n)
	// rec(motive, z, s, n) eliminates n into motive, which does not depend on n.
	rec := func(motive, z *Expr, s func(k, ih *Expr) *Expr, n *Expr) *Expr {
		return App(Const(natName.Append("Rec"), LNum(1)),
			lamK("_", nat, func(*Expr) *Expr { return motive }),
			z,
			lamK("k", nat, func(k *Expr) *Expr {
				return lamK("ih", motive, func(ih *Expr) *Expr { return s(k, ih) })
			}),
			n)
	}
	// ite(b, t, e) is if b then t else e, for t, e : Nat.
	ite := func(b, t, e *Expr) *Expr {
		return App(Const(boolName.Append("Rec"), LNum(1)),
			lamK("_", boolT, func(*Expr) *Expr { return nat }), e, t, b)
	}
	c := func(name string) *Expr { return Const(natName.Append(name)) }
	binop := func(f func(m, n *Expr) *Expr) *Expr {
		return lamK("m", nat, func(m *Expr) *Expr {
			return lamK("n", nat, func(n *Expr) *Expr { return f(m, n) })
		})
	}
	// aux(fuel, m, n) for division and remainder: while 0 < n ≤ m,
	// subtract n from m. Fuel m+1 suffices.
	aux := func(base func(m *Expr) *Expr, step func(ih, m *Expr) *Expr) *Expr {
		motive := arrowK(nat, n2n)
		return lamK("fuel", nat, func(fuel *Expr) *Expr {
			return rec(motive,
				binop(func(m, n *Expr) *Expr { return base(m) }),
				func(_, ih *Expr) *Expr {
					return binop(func(m, n *Expr) *Expr {
						cond := App(c("Ble"), App(succ, zero), n)
						le := App(c("Ble"), n, m)
						more := step(App(ih, App(c("Sub"), m, n), n), m)
						return ite(cond, ite(le, more, base(m)), base(m))
					})
				},
				fuel)
		})
	}
	boolOp := func(zeroCase func(n *Expr) *Expr) *Expr {
		// Recursion on m into Nat → Bool; the successor case peels n.
		motive := arrowK(nat, boolT)
		return binop(func(m, n *Expr) *Expr {
			f := rec(motive,
				lamK("n", nat, zeroCase),
				func(_, ih *Expr) *Expr {
					return lamK("n", nat, func(n *Expr) *Expr {
						return App(Const(natName.Append("Rec"), LNum(1)),
							lamK("_", nat, func(*Expr) *Expr { return boolT }),
							Const(boolFalse),
							lamK("j", nat, func(j *Expr) *Expr {
								return lamK("_", boolT, func(*Expr) *Expr { return App(ih, j) })
							}),
							n)
					})
				},
				m)
			return App(f, n)
		})
	}
	isZero := func(n *Expr) *Expr {
		return App(Const(natName.Append("Rec"), LNum(1)),
			lamK("_", nat, func(*Expr) *Expr { return boolT }),
			Const(boolTrue),
			lamK("j", nat, func(*Expr) *Expr {
				return lamK("_", boolT, func(*Expr) *Expr { return Const(boolFalse) })
			}),
			n)
	}
	return []natDef{
		{natName.Append("Pred"), n2n, lamK("n", nat, func(n *Expr) *Expr {
			return rec(nat, zero, func(k, _ *Expr) *Expr { return k }, n)
		})},
		{natName.Append("Add"), bin, binop(func(m, n *Expr) *Expr {
			return rec(nat, m, func(_, ih *Expr) *Expr { return App(succ, ih) }, n)
		})},
		{natName.Append("Sub"), bin, binop(func(m, n *Expr) *Expr {
			return rec(nat, m, func(_, ih *Expr) *Expr { return App(c("Pred"), ih) }, n)
		})},
		{natName.Append("Mul"), bin, binop(func(m, n *Expr) *Expr {
			return rec(nat, zero, func(_, ih *Expr) *Expr { return App(c("Add"), ih, m) }, n)
		})},
		{natName.Append("Pow"), bin, binop(func(m, n *Expr) *Expr {
			return rec(nat, App(succ, zero), func(_, ih *Expr) *Expr { return App(c("Mul"), ih, m) }, n)
		})},
		{natName.Append("Beq"), arrowK(nat, arrowK(nat, boolT)), boolOp(isZero)},
		{natName.Append("Ble"), arrowK(nat, arrowK(nat, boolT)),
			boolOp(func(*Expr) *Expr { return Const(boolTrue) })},
		{natName.Append("DivAux"), arrowK(nat, bin),
			aux(func(*Expr) *Expr { return zero }, func(ih, _ *Expr) *Expr { return App(succ, ih) })},
		{natName.Append("ModAux"), arrowK(nat, bin),
			aux(func(m *Expr) *Expr { return m }, func(ih, _ *Expr) *Expr { return ih })},
		{natName.Append("Div"), bin, binop(func(m, n *Expr) *Expr {
			return App(c("DivAux"), App(succ, m), m, n)
		})},
		{natName.Append("Mod"), bin, binop(func(m, n *Expr) *Expr {
			return App(c("ModAux"), App(succ, m), m, n)
		})},
	}
}
