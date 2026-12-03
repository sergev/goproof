package kernel

var (
	listName   = MkName("std/prelude", "List")
	listNil    = listName.Append("Nil")
	listCons   = listName.Append("Cons")
	charName   = MkName("std/prelude", "Char")
	charOfNat  = charName.Append("OfNat")
	stringName = MkName("std/prelude", "String")
	stringMk   = stringName.Append("Mk")
)

// InitString enables string literals. A literal stands for
// String.Mk(List.Cons(Char.OfNat(c₁), …, List.Nil)), with one code point
// per character, as in Lean. The prelude declares List, Char, Char.OfNat,
// String, and String.Mk; InitString checks their types, so that every
// expansion is well-typed. Nat must be initialized first.
func (env *Env) InitString() (err error) {
	env.tail = nil
	defer catch(&err)
	c := newChecker(env, stringName, []string{"u"})
	if !env.natReady {
		c.fail("Nat must be initialized before strings", nil)
	}
	if env.strReady {
		c.fail("strings are already initialized", nil)
	}
	u := LParam("u")
	typeU := Sort(LSucc(u))
	typ := Sort(LNum(1))
	char, str := Const(charName), Const(stringName)
	list := func(l *Level, a *Expr) *Expr { return App(Const(listName, l), a) }
	want := []struct {
		name    Name
		nlevels int
		ty      *Expr
	}{
		{listName, 1, arrowK(typeU, typeU)},
		{listNil, 1, piK("A", BImplicit, typeU, func(a *Expr) *Expr { return list(u, a) })},
		{listCons, 1, piK("A", BImplicit, typeU, func(a *Expr) *Expr {
			return arrowK(a, arrowK(list(u, a), list(u, a)))
		})},
		{charName, 0, typ},
		{charOfNat, 0, arrowK(Const(natName), char)},
		{stringName, 0, typ},
		{stringMk, 0, arrowK(list(LZero(), char), str)},
	}
	for _, w := range want {
		c.decl = w.name
		d, ok := env.decls[w.name]
		if !ok {
			c.fail("must be declared before strings", nil)
		}
		ty := d.ty
		if w.nlevels == 1 {
			if len(d.lparams) != 1 {
				c.fail("must have one level parameter", nil)
			}
			ty = instantiateLevelParams(ty, d.lparams, []*Level{u})
		} else if len(d.lparams) != 0 {
			c.fail("must have no level parameters", nil)
		}
		if !c.isDefEq(ty, w.ty) {
			c.failMismatch("has the wrong type for strings", nil, w.ty, ty)
		}
	}
	for n, k := range map[Name]DeclKind{listName: DInduct, listNil: DCtor, listCons: DCtor, stringMk: DCtor} {
		if env.decls[n].kind != k {
			c.decl = n
			c.fail("has the wrong kind of declaration for strings", nil)
		}
	}
	env.strReady = true
	env.record(Record{Kind: RecInitString})
	return nil
}

// strLitToCtor returns the expansion of a string literal.
func strLitToCtor(e *Expr) *Expr {
	char := Const(charName)
	l := App(Const(listNil, LZero()), char)
	runes := []rune(e.str)
	for i := len(runes) - 1; i >= 0; i-- {
		ch := App(Const(charOfNat), NatLitU(uint64(runes[i])))
		l = App(Const(listCons, LZero()), char, ch, l)
	}
	return App(Const(stringMk), l)
}

func (c *checker) inferStrLit(e *Expr) *Expr {
	if !c.env.strReady {
		c.fail("string literal before strings are initialized", e)
	}
	return Const(stringName)
}
