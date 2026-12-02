// The instance MyNatMul names MyNat.Mul, whose body needs MyNatAdd, an
// instance of another file: order checks MyNatAdd first.
package instorder

instance MyNatMul Mul[MyNat] {mul: MyNat.Mul}

func (m MyNat) Mul(n MyNat) MyNat {
	switch n {
	case Zero:    MyNat.Zero
	case Succ(k): m.Mul(k) + m
	}
}
