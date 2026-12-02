package prelude

// The reflected linear arithmetic behind the tactic omega (spec §7.8).
// The tactic states its facts as terms over atoms, whose Denote is the
// user's expression definitionally, turns them into linear combinations
// by Linear, and refutes them with a certificate that Check verifies by
// computation. CheckSound makes that a proof.

// Laws of Int that the proofs below use.
theorem (x Int) AddAddAdd(y, z, w Int) x + y + (z+w) == x + z + (y+w) {
	rewrite x.AddAssoc(y, z+w), <-y.AddAssoc(z, w), y.AddComm(z), z.AddAssoc(y, w), <-x.AddAssoc(z, y+w)
}

theorem (x Int) ZeroMul() 0 * x == 0 {
	rewrite Int.OfNat(0).MulComm(x)
	exact x.MulZero()
}

theorem (x Int) NegOneMul() (-1) * x == -x {
	exact negUnique(x, (-1)*x, x.addNegOneMul())
}

theorem (x Int) addNegOneMul() x + (-1)*x == 0 {
	calc {
		x + (-1)*x == 1*x + (-1)*x : proof { rewrite x.OneMul() }
		_ == (1 + -1) * x          : Int.OfNat(1).RightDistrib(-1, x).Symm()
		_ == Int.OfNat(0)          : x.ZeroMul()
	}
}

// A linear combination c + cs[0]*xs[0] + cs[1]*xs[1] + … over the atoms
// xs.
type Lin struct {
	c  Int
	cs List[Int]
}

func Dot(cs, xs List[Int]) Int {
	switch cs, xs {
	case Nil, _:                   0
	case Cons(_, _), Nil:          0
	case Cons(c, cr), Cons(x, xr): c*x + Dot(cr, xr)
	}
}

func (p Lin) Eval(xs List[Int]) Int { p.c + Dot(p.cs, xs) }

func AddCs(as, bs List[Int]) List[Int] {
	switch as, bs {
	case Nil, _:                   bs
	case Cons(a, ar), Nil:         Cons(a, ar)
	case Cons(a, ar), Cons(b, br): Cons(a+b, AddCs(ar, br))
	}
}

func ScaleCs(k Int, as List[Int]) List[Int] {
	switch as {
	case Nil:         Nil
	case Cons(a, ar): Cons(k*a, ScaleCs(k, ar))
	}
}

func (p Lin) Add(q Lin) Lin { Lin{p.c + q.c, AddCs(p.cs, q.cs)} }

func (p Lin) Scale(k Int) Lin { Lin{k * p.c, ScaleCs(k, p.cs)} }

theorem DotAdd(as, bs, xs List[Int]) Dot(AddCs(as, bs), xs) == Dot(as, xs) + Dot(bs, xs) {
	cases as {
	case Nil: exact Dot(bs, xs).ZeroAdd().Symm()
	case Cons(a, ar):
		cases bs {
		case Nil: exact Dot(List.Cons(a, ar), xs).AddZero().Symm()
		case Cons(b, br):
			cases xs {
			case Nil: rfl
			case Cons(x, xr):
				show (a+b)*x + Dot(AddCs(ar, br), xr) == a*x + Dot(ar, xr) + (b*x+Dot(br, xr))
				rewrite DotAdd(ar, br, xr), a.RightDistrib(b, x)
				exact (a * x).AddAddAdd(b*x, Dot(ar, xr), Dot(br, xr))
			}
		}
	}
}

theorem DotScale(k Int, as, xs List[Int]) Dot(ScaleCs(k, as), xs) == k * Dot(as, xs) {
	cases as {
	case Nil: exact k.MulZero().Symm()
	case Cons(a, ar):
		cases xs {
		case Nil: exact k.MulZero().Symm()
		case Cons(x, xr):
			show k*a*x + Dot(ScaleCs(k, ar), xr) == k*(a*x+Dot(ar, xr))
			rewrite DotScale(k, ar, xr), k.LeftDistrib(a*x, Dot(ar, xr)), k.MulAssoc(a, x)
		}
	}
}

theorem (p Lin) EvalAdd(q Lin, xs List[Int]) p.Add(q).Eval(xs) == p.Eval(xs) + q.Eval(xs) {
	show p.c + q.c + Dot(AddCs(p.cs, q.cs), xs) == p.c + Dot(p.cs, xs) + (q.c+Dot(q.cs, xs))
	rewrite DotAdd(p.cs, q.cs, xs), <-p.c.AddAddAdd(q.c, Dot(p.cs, xs), Dot(q.cs, xs))
}

theorem (p Lin) EvalScale(k Int, xs List[Int]) p.Scale(k).Eval(xs) == k * p.Eval(xs) {
	show k*p.c + Dot(ScaleCs(k, p.cs), xs) == k*(p.c+Dot(p.cs, xs))
	rewrite DotScale(k, p.cs, xs), k.LeftDistrib(p.c, Dot(p.cs, xs))
}

// Terms over atoms, as the tactic reads the user's expressions. Denote
// is the expression, definitionally: atoms are found in a literal list.
type Term inductive {
	Atom(i Nat)
	Lit(c Int)
	Plus(a, b Term)
	Minus(a, b Term)
	Opp(a Term)
	Times(c Int, a Term)
	TimesR(a Term, c Int)
}

func GetInt(xs List[Int], i Nat) Int {
	switch xs, i {
	case Nil, _:              0
	case Cons(x, _), Zero:    x
	case Cons(_, r), Succ(k): GetInt(r, k)
	}
}

func (t Term) Denote(xs List[Int]) Int {
	switch t {
	case Atom(i):      GetInt(xs, i)
	case Lit(c):       c
	case Plus(a, b):   a.Denote(xs) + b.Denote(xs)
	case Minus(a, b):  a.Denote(xs) - b.Denote(xs)
	case Opp(a):       -a.Denote(xs)
	case Times(c, a):  c * a.Denote(xs)
	case TimesR(a, c): a.Denote(xs) * c
	}
}

func UnitCs(i Nat) List[Int] {
	switch i {
	case Zero:    {1}
	case Succ(k): Cons(0, UnitCs(k))
	}
}

func (t Term) Linear() Lin {
	switch t {
	case Atom(i):      Lin{0, UnitCs(i)}
	case Lit(c):       Lin{c, Nil}
	case Plus(a, b):   a.Linear().Add(b.Linear())
	case Minus(a, b):  a.Linear().Add(b.Linear().Scale(-1))
	case Opp(a):       a.Linear().Scale(-1)
	case Times(c, a):  a.Linear().Scale(c)
	case TimesR(a, c): a.Linear().Scale(c)
	}
}

theorem DotUnit(i Nat, xs List[Int]) Dot(UnitCs(i), xs) == GetInt(xs, i) {
	cases i {
	case Zero:
		cases xs {
		case Nil: rfl
		case Cons(x, r):
			show 1*x + 0 == x
			rewrite (1 * x).AddZero(), x.OneMul()
		}
	case Succ(k):
		cases xs {
		case Nil: rfl
		case Cons(x, r):
			show 0*x + Dot(UnitCs(k), r) == GetInt(r, k)
			rewrite x.ZeroMul(), Dot(UnitCs(k), r).ZeroAdd(), DotUnit(k, r)
		}
	}
}

theorem (t Term) DenoteLinear(xs List[Int]) t.Denote(xs) == t.Linear().Eval(xs) {
	cases t {
	case Atom(i):
		show GetInt(xs, i) == 0 + Dot(UnitCs(i), xs)
		rewrite DotUnit(i, xs), GetInt(xs, i).ZeroAdd()
	case Lit(c):
		show c == c + 0
		rewrite c.AddZero()
	case Plus(a, b):
		show a.Denote(xs) + b.Denote(xs) == a.Linear().Add(b.Linear()).Eval(xs)
		rewrite a.Linear().EvalAdd(b.Linear(), xs), a.DenoteLinear(xs), b.DenoteLinear(xs)
	case Minus(a, b):
		show a.Denote(xs) - b.Denote(xs) == a.Linear().Add(b.Linear().Scale(-1)).Eval(xs)
		rewrite a.Linear().EvalAdd(b.Linear().Scale(-1), xs), b.Linear().EvalScale(-1, xs), b.Linear().Eval(xs).NegOneMul()
		rewrite a.DenoteLinear(xs), b.DenoteLinear(xs), a.Linear().Eval(xs).SubEq(b.Linear().Eval(xs))
	case Opp(a):
		show -a.Denote(xs) == a.Linear().Scale(-1).Eval(xs)
		rewrite a.Linear().EvalScale(-1, xs), a.Linear().Eval(xs).NegOneMul(), a.DenoteLinear(xs)
	case Times(c, a):
		show c * a.Denote(xs) == a.Linear().Scale(c).Eval(xs)
		rewrite a.Linear().EvalScale(c, xs), a.DenoteLinear(xs)
	case TimesR(a, c):
		show a.Denote(xs) * c == a.Linear().Scale(c).Eval(xs)
		rewrite a.Linear().EvalScale(c, xs), a.DenoteLinear(xs), a.Linear().Eval(xs).MulComm(c)
	}
}

// A fact about a term, as the tactic states it, as a fact about its
// linear combination.
theorem (t Term) LinearFact(xs List[Int], h NonNeg(t.Denote(xs))) NonNeg(t.Linear().Eval(xs)) {
	rewrite <-t.DenoteLinear(xs)
	exact h
}

// Facts: each linear combination is non-negative.
func Holds(fs List[Lin], xs List[Int]) Prop {
	switch fs {
	case Nil:        True
	case Cons(f, r): NonNeg(f.Eval(xs)) && Holds(r, xs)
	}
}

func GetLin(fs List[Lin], i Nat) Lin {
	switch fs, i {
	case Nil, _:              Lin{0, Nil}
	case Cons(f, _), Zero:    f
	case Cons(_, r), Succ(k): GetLin(r, k)
	}
}

theorem GetHolds(fs List[Lin], i Nat, xs List[Int], h Holds(fs, xs)) NonNeg(GetLin(fs, i).Eval(xs)) {
	cases fs {
	case Nil: exact NonNeg.Mk(0)
	case Cons(f, r):
		cases i {
		case Zero:    exact h.left
		case Succ(k): exact GetHolds(r, k, xs, h.right)
		}
	}
}

// Steps of a certificate. Each adds a fact, in front of the others.
type Step inductive {
	// a times fact i plus b times fact j.
	Comb(i, j, a, b Nat)
	// Fact i is d + g*(cs·xs) with g >= 1; then c + cs·xs is a fact, if
	// d < g*c + g: tightening, as the atoms are integers.
	Tight(i, g Nat, c Int, cs List[Int])
	// Either c + cs·xs is a fact, refuted by the next n steps, or its
	// negation, -(c + cs·xs) - 1: a case split, as the Omega test's dark
	// and grey shadows need.
	Split(c Int, cs List[Int], n Nat)
}

func IntsEq(as, bs List[Int]) Bool {
	switch as, bs {
	case Nil, Nil:                 true
	case Nil, Cons(_, _):          false
	case Cons(_, _), Nil:          false
	case Cons(a, ar), Cons(b, br): and(decide(a == b), IntsEq(ar, br))
	}
}

func AllZero(cs List[Int]) Bool {
	switch cs {
	case Nil:        true
	case Cons(c, r): and(decide(c == 0), AllZero(r))
	}
}

func (s Step) Ok(fs List[Lin]) Bool {
	switch s {
	case Comb(_, _, _, _): true
	case Split(_, _, _):   false
	case Tight(i, g, c, cs):
		and(Nat.Ble(1, g), and(IntsEq(GetLin(fs, i).cs, ScaleCs(Int.OfNat(g), cs)), decide(GetLin(fs, i).c < Int.OfNat(g)*c+Int.OfNat(g))))
	}
}

func (s Step) Fact(fs List[Lin]) Lin {
	switch s {
	case Comb(i, j, a, b):   GetLin(fs, i).Scale(Int.OfNat(a)).Add(GetLin(fs, j).Scale(Int.OfNat(b)))
	case Tight(_, _, c, cs): Lin{c, cs}
	case Split(c, cs, _):    Lin{c, cs}
	}
}

// The last fact refutes the others: no atoms, and a negative constant.
func Refutes(p Lin) Bool { and(AllZero(p.cs), decide(p.c < 0)) }

// Not is the negation of a fact: not p >= 0 is -p - 1 >= 0.
func (p Lin) Not() Lin { p.Scale(-1).Add(Lin{-1, Nil}) }

func TakeSteps(n Nat, ss List[Step]) List[Step] {
	switch n, ss {
	case Zero, _:             Nil
	case Succ(_), Nil:        Nil
	case Succ(k), Cons(s, r): Cons(s, TakeSteps(k, r))
	}
}

func DropSteps(n Nat, ss List[Step]) List[Step] {
	switch n, ss {
	case Zero, _:             ss
	case Succ(_), Nil:        Nil
	case Succ(k), Cons(_, r): DropSteps(k, r)
	}
}

// Check replays the steps on the facts, within fuel, which bounds the
// nesting of splits: the length of the steps suffices.
func Check(fuel Nat, fs List[Lin], steps List[Step]) Bool {
	switch fuel, steps {
	case Zero, _:      false
	case Succ(_), Nil: Refutes(GetLin(fs, 0))
	case Succ(k), Cons(s, r):
		switch s {
		case Split(c, cs, n): and(Check(k, Cons(Lin{c, cs}, fs), TakeSteps(n, r)), Check(k, Cons(Lin{c, cs}.Not(), fs), DropSteps(n, r)))
		default:              and(s.Ok(fs), Check(k, Cons(s.Fact(fs), fs), r))
		}
	}
}

// The soundness of Check.
theorem (x Bool) AndEqTrue(y Bool, h and(x, y) == true) x == true && y == true {
	cases x {
	case false: exact False.Rec[motive: func(_ False) { Bool.false == true && y == true }](FalseNeTrue(h))
	case true:  exact And.Mk(Eq.Refl, h)
	}
}

theorem DecideTrue[p Prop, d Decidable[p]](h decide(p) == true) p { exact OfDecideEqTrue(d)(h) }

theorem IntsEqSound(as, bs List[Int], h IntsEq(as, bs) == true) as == bs {
	cases as {
	case Nil:
		cases bs {
		case Nil:        rfl
		case Cons(b, r): exact False.Rec[motive: func(_ False) { List.Nil == List.Cons(b, r) }](FalseNeTrue(h))
		}
	case Cons(a, ar):
		cases bs {
		case Nil: exact False.Rec[motive: func(_ False) { List.Cons(a, ar) == List.Nil }](FalseNeTrue(h))
		case Cons(b, br):
			cases decide(a == b).AndEqTrue(IntsEq(ar, br), h) {
			case Mk(h1, h2):
				rewrite DecideTrue(h1), IntsEqSound(ar, br, h2)
			}
		}
	}
}

theorem DotZero(cs, xs List[Int], h AllZero(cs) == true) Dot(cs, xs) == 0 {
	cases cs {
	case Nil: rfl
	case Cons(c, r):
		cases decide(c == 0).AndEqTrue(AllZero(r), h) {
		case Mk(h1, h2):
			cases xs {
			case Nil: rfl
			case Cons(x, xr):
				show c*x + Dot(r, xr) == 0
				rewrite DecideTrue(h1), x.ZeroMul(), DotZero(r, xr, h2)
			}
		}
	}
}

theorem NonNegScale(a Nat, x Int, h NonNeg(x)) NonNeg(Int.OfNat(a) * x) {
	cases h {
	case Mk(n): exact NonNeg.Mk(a * n)
	}
}

theorem (c Int) NotNonNegNeg(h1 NonNeg(c), h2 c < 0) False {
	cases h1 {
	case Mk(n): cases h2
	}
}

// g*y >= 1 and g >= 1: y >= 1.
theorem PosOfMulPos(g Nat, y Int, hg 1 <= g, h 1 <= Int.OfNat(g) * y) 1 <= y {
	cases g {
	case Zero: contradiction
	case Succ(g1):
		cases y {
		case OfNat(n):
			cases n {
			case Zero:    cases h
			case Succ(k): exact Nat.OfNatLe(1, k+1, Nat.ZeroLe(k))
			}
		case NegSucc(n): cases h
		}
	}
}

theorem (x Int) AddRightCommI(y, z Int) x + y + z == x + z + y {
	rewrite x.AddAssoc(y, z), y.AddComm(z), <-x.AddAssoc(z, y)
}

theorem (z Int) ZeroLeOf(h NonNeg(z)) 0 <= z {
	show NonNeg(z + 0)
	rewrite z.AddZero()
	exact h
}

// Tightening: d + g*D >= 0 and d < g*c + g give c + D >= 0.
theorem TightSound(g Nat, c, d, D Int, hg 1 <= g, hlt d < Int.OfNat(g)*c + Int.OfNat(g), h NonNeg(d + Int.OfNat(g)*D)) NonNeg(c + D) {
	var e1 1 <= c + D + 1 = PosOfMulPos(
		g,
		c+D+1,
		hg,
		proof {
			calc {
				1 <= d + Int.OfNat(g)*D + 1                         : Int.OfNat(0).AddLeAdd(d+Int.OfNat(g)*D, 1, (d + Int.OfNat(g)*D).ZeroLeOf(h))
				_ == d + 1 + Int.OfNat(g)*D                         : d.AddRightCommI(Int.OfNat(g)*D, 1)
				_ <= Int.OfNat(g)*c + Int.OfNat(g) + Int.OfNat(g)*D : (d + 1).AddLeAdd(Int.OfNat(g)*c+Int.OfNat(g), Int.OfNat(g)*D, hlt)
				_ == Int.OfNat(g) * (c+D+1)                         : proof {
					rewrite Int.OfNat(g).LeftDistrib(c+D, 1), Int.OfNat(g).LeftDistrib(c, D), Int.OfNat(g).MulOne()
					exact (Int.OfNat(g) * c).AddRightCommI(Int.OfNat(g), Int.OfNat(g)*D)
				}
			}
		},
	)
	var e2 NonNeg(c + D + 1 - 1) = e1
	rewrite (c + D).AddSubCancelRight(1) at e2
	exact e2
}

theorem (s Step) StepSound(fs List[Lin], xs List[Int], ok s.Ok(fs) == true, h Holds(fs, xs)) NonNeg(s.Fact(fs).Eval(xs)) {
	cases s {
	case Comb(i, j, a, b):
		show NonNeg(GetLin(fs, i).Scale(Int.OfNat(a)).Add(GetLin(fs, j).Scale(Int.OfNat(b))).Eval(xs))
		rewrite GetLin(fs, i).Scale(Int.OfNat(a)).EvalAdd(GetLin(fs, j).Scale(Int.OfNat(b)), xs)
		rewrite GetLin(fs, i).EvalScale(Int.OfNat(a), xs), GetLin(fs, j).EvalScale(Int.OfNat(b), xs)
		exact nonNegAdd(_, _, NonNegScale(a, _, GetHolds(fs, i, xs, h)), NonNegScale(b, _, GetHolds(fs, j, xs, h)))
	case Split(_, _, _):
		exfalso
		exact FalseNeTrue(ok)
	case Tight(i, g, c, cs):
		cases Nat.Ble(1, g).AndEqTrue(_, ok) {
		case Mk(hg, ok2):
			cases IntsEq(GetLin(fs, i).cs, ScaleCs(Int.OfNat(g), cs)).AndEqTrue(_, ok2) {
			case Mk(heq, hlt):
				var hf NonNeg(GetLin(fs, i).c + Dot(GetLin(fs, i).cs, xs)) = GetHolds(fs, i, xs, h)
				rewrite IntsEqSound(_, _, heq), DotScale(Int.OfNat(g), cs, xs) at hf
				exact TightSound(g, c, GetLin(fs, i).c, Dot(cs, xs), hg, DecideTrue(hlt), hf)
			}
		}
	}
}

// A fact or its negation holds.
theorem (z Int) NonNegOr() NonNeg(z) || NonNeg(-z-1) {
	cases z {
	case OfNat(n): exact Or.Inl(NonNeg.Mk(n))
	case NegSucc(n):
		right
		exact Int.NegSucc(n).NotNonNeg(
			proof {
				intro h
				cases h
			},
		)
	}
}

theorem (p Lin) SplitSound(xs List[Int]) NonNeg(p.Eval(xs)) || NonNeg(p.Not().Eval(xs)) {
	cases p.Eval(xs).NonNegOr() {
	case Inl(y): exact Or.Inl(y)
	case Inr(y):
		right
		show NonNeg(p.Scale(-1).Add(Lin{-1, Nil}).Eval(xs))
		rewrite p.Scale(-1).EvalAdd(Lin{-1, Nil}, xs), p.EvalScale(-1, xs), p.Eval(xs).NegOneMul()
		exact y
	}
}

theorem CheckSound(fuel Nat, steps List[Step], fs List[Lin], xs List[Int], hc Check(fuel, fs, steps) == true, h Holds(fs, xs)) False {
	cases fuel {
	case Zero: exact FalseNeTrue(hc)
	case Succ(k):
		cases steps {
		case Nil:
			cases AllZero(GetLin(fs, 0).cs).AndEqTrue(_, hc) {
			case Mk(hz, hneg):
				var hf NonNeg(GetLin(fs, 0).c + Dot(GetLin(fs, 0).cs, xs)) = GetHolds(fs, 0, xs, h)
				rewrite DotZero(_, xs, hz), GetLin(fs, 0).c.AddZero() at hf
				exact GetLin(fs, 0).c.NotNonNegNeg(hf, DecideTrue(hneg))
			}
		case Cons(s, r):
			cases s {
			case Split(c, cs, n):
				cases Check(k, List.Cons(Lin{c, cs}, fs), TakeSteps(n, r)).AndEqTrue(_, hc) {
				case Mk(h1, h2):
					cases Lin{c, cs}.SplitSound(xs) {
					case Inl(y): exact CheckSound(k, TakeSteps(n, r), List.Cons(Lin{c, cs}, fs), xs, h1, And.Mk(y, h))
					case Inr(y): exact CheckSound(k, DropSteps(n, r), List.Cons(Lin{c, cs}.Not(), fs), xs, h2, And.Mk(y, h))
					}
				}
			case Comb(i, j, a, b):
				cases Step.Comb(i, j, a, b).Ok(fs).AndEqTrue(_, hc) {
				case Mk(ok, rest):
					exact CheckSound(k, r, List.Cons(Step.Comb(i, j, a, b).Fact(fs), fs), xs, rest, And.Mk(Step.Comb(i, j, a, b).StepSound(fs, xs, ok, h), h))
				}
			case Tight(i, g, c, cs):
				cases Step.Tight(i, g, c, cs).Ok(fs).AndEqTrue(_, hc) {
				case Mk(ok, rest):
					exact CheckSound(k, r, List.Cons(Step.Tight(i, g, c, cs).Fact(fs), fs), xs, rest, And.Mk(Step.Tight(i, g, c, cs).StepSound(fs, xs, ok, h), h))
				}
			}
		}
	}
}

// The lemmas with which the tactic states its facts.
var [p, q Prop]

// A decidable target is proved by refuting its negation.
theorem ByContra[d Decidable[p]](h !p -> False) p {
	exact switch d {
	case IsFalse(n): False.Rec[motive: func(_ False) { p }](h(n))
	case IsTrue(y):  y
	}
}

theorem OrElim(h p || q, f p -> False, g q -> False) False {
	exact Or.Rec[motive: func(_ p || q) { False }](f, g, h)
}

theorem NotAndOr[d Decidable[p]](h !(p && q)) !p || !q {
	exact switch d {
	case IsFalse(n): Or.Inl(n)
	case IsTrue(y):  Or.Inr(func(z q) { h(And.Mk(y, z)) })
	}
}

theorem NotOrAnd(h !(p || q)) !p && !q {
	exact And.Mk(func(y p) { h(Or.Inl(y)) }, func(z q) { h(Or.Inr(z)) })
}

theorem ImpCases[d Decidable[p]](h p -> q) !p || q {
	exact switch d {
	case IsFalse(n): Or.Inl(n)
	case IsTrue(y):  Or.Inr(h(y))
	}
}

theorem NotNotElim[d Decidable[p]](h !!p) p { exact ByContra(h) }

// Integers: not z >= 0 is -z - 1 >= 0, and equations and their negations.
theorem (z Int) NotNonNeg(h !NonNeg(z)) NonNeg(-z - 1) {
	cases z {
	case OfNat(n): exact False.Rec[motive: func(_ False) { NonNeg(-Int.OfNat(n) - 1) }](h(NonNeg.Mk(n)))
	case NegSucc(k):
		show NonNeg(Int.OfNat(k + 1) - Int.OfNat(1))
		rewrite <-(k + 1).OfNatSub(1, Nat.ZeroLe(k))
		exact NonNeg.Mk(k)
	}
}

theorem (a Int) EqNonNeg(b Int, h a == b) NonNeg(b - a) {
	rewrite h, b.SubEq(b), b.AddNeg()
	exact NonNeg.Mk(0)
}

theorem (a Int) AddSubSelf(b Int) a + (b-a) == b {
	rewrite b.SubEq(a), <-a.AddAssoc(b, -a), a.AddComm(b), b.AddAssoc(a, -a), a.AddNeg(), b.AddZero()
}

theorem (a Int) EqOfSubZero(b Int, h b - a == 0) a == b {
	calc {
		a == a + 0     : a.AddZero().Symm()
		_ == a + (b-a) : proof { rewrite h }
		_ == b         : a.AddSubSelf(b)
	}
}

// a != b: b - a - 1 >= 0, or a - b - 1 >= 0, as -(b - a) - 1 >= 0.
theorem (a Int) NeCases(b Int, h !(a == b)) NonNeg(b - a - 1) || NonNeg(-(b - a)-1) {
	exact (b - a).NeZeroCases(func(e b - a == 0) { h(a.EqOfSubZero(b, e)) })
}

theorem (z Int) NeZeroCases(h !(z == 0)) NonNeg(z - 1) || NonNeg(-z-1) {
	cases z {
	case OfNat(n):
		cases n {
		case Zero: exact False.Rec[motive: func(_ False) { NonNeg(Int.OfNat(0) - 1) || NonNeg(-Int.OfNat(0)-1) }](h(Eq.Refl))
		case Succ(k):
			left
			show NonNeg(Int.OfNat(k + 1) - Int.OfNat(1))
			rewrite <-(k + 1).OfNatSub(1, Nat.ZeroLe(k))
			exact NonNeg.Mk(k)
		}
	case NegSucc(k):
		right
		show NonNeg(Int.OfNat(k + 1) - Int.OfNat(1))
		rewrite <-(k + 1).OfNatSub(1, Nat.ZeroLe(k))
		exact NonNeg.Mk(k)
	}
}

// Natural numbers, as integers.
theorem (x Nat) NatLtOfNotLe(y Nat, h !(x <= y)) y < x {
	cases y.LtOrGe(x) {
	case Inl(l): exact l
	case Inr(g): exact False.Rec[motive: func(_ False) { y < x }](h(g))
	}
}

theorem (x Nat) NatNeCases(y Nat, h !(x == y)) x < y || y < x {
	cases x.LtOrGe(y) {
	case Inl(l): left; exact l
	case Inr(g):
		cases y.LtOrGe(x) {
		case Inl(l):  right; exact l
		case Inr(g2): exact False.Rec[motive: func(_ False) { x < y || y < x }](h(x.LeAntisymm(y, g2, g)))
		}
	}
}

theorem (m Nat) NatSubCases(n Nat) n <= m && Int.OfNat(m-n) == Int.OfNat(m) - Int.OfNat(n) || m < n && Int.OfNat(m-n) == 0 {
	cases m.LtOrGe(n) {
	case Inl(l):
		right
		exact And.Mk(l, CongrArg(Int.OfNat, m.SubEqZero(n, m.LeOfLt(n, l))))
	case Inr(g):
		left
		exact And.Mk(g, m.OfNatSub(n, g))
	}
}

theorem (x Nat) NatDivMod(k Nat, hk 0 < k) Int.OfNat(x) == Int.OfNat(k)*Int.OfNat(x/k) + Int.OfNat(x%k) && Int.OfNat(x%k) < Int.OfNat(k) {
	exact And.Mk(CongrArg(Int.OfNat, x.DivAddMod(k).Symm()), (x % k).OfNatLt(k, x.ModLt(k, hk)))
}

// The linear normal form of simp (spec §7.8): two terms whose linear
// combinations are the same, up to trailing zero coefficients, denote
// the same.
func CsEq(as, bs List[Int]) Bool {
	switch as, bs {
	case Nil, _:                   AllZero(bs)
	case Cons(_, _), Nil:          AllZero(as)
	case Cons(a, ar), Cons(b, br): and(decide(a == b), CsEq(ar, br))
	}
}

func (a Lin) Same(b Lin) Bool { and(decide(a.c == b.c), CsEq(a.cs, b.cs)) }

theorem CsEqSound(as, bs, xs List[Int], h CsEq(as, bs) == true) Dot(as, xs) == Dot(bs, xs) {
	cases as {
	case Nil: exact DotZero(bs, xs, h).Symm()
	case Cons(a, ar):
		cases bs {
		case Nil: exact DotZero(List.Cons(a, ar), xs, h)
		case Cons(b, br):
			cases decide(a == b).AndEqTrue(CsEq(ar, br), h) {
			case Mk(h1, h2):
				cases xs {
				case Nil: rfl
				case Cons(x, xr):
					show a*x + Dot(ar, xr) == b*x + Dot(br, xr)
					rewrite DecideTrue(h1), CsEqSound(ar, br, xr, h2)
				}
			}
		}
	}
}

theorem (t Term) NormEq(u Term, xs List[Int], h t.Linear().Same(u.Linear()) == true) t.Denote(xs) == u.Denote(xs) {
	cases decide(t.Linear().c == u.Linear().c).AndEqTrue(CsEq(t.Linear().cs, u.Linear().cs), h) {
	case Mk(h1, h2):
		rewrite t.DenoteLinear(xs), u.DenoteLinear(xs)
		show t.Linear().c + Dot(t.Linear().cs, xs) == u.Linear().c + Dot(u.Linear().cs, xs)
		rewrite DecideTrue(h1), CsEqSound(t.Linear().cs, u.Linear().cs, xs, h2)
	}
}
