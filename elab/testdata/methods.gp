package p

// Methods (§6.5).

type Seq[A Type] inductive {
	Empty
	More(head A, tail Seq[A])
}

// A is bound by the receiver.
func (s Seq[A]) push(x A) Seq[A] { More(x, s) }

theorem (s Seq[A]) PushHead(x A) s.push(x) == More(x, s) { exact Refl }

type Point struct {
	x, y Nat
}

func (p Point) sum() Nat { p.x + p.y }

func (p Point) swap() Point { Point{p.y, p.x} }

theorem (p Point) SwapSum() p.swap().sum() == p.y + p.x { exact Refl }

// A method used before its declaration.
func early() Nat { Point{2, 2}.triple() }

func (p Point) triple() Nat { p.x + p.x + p.x }

// A method expression.
func viaType() Nat { Point.sum(Point{1, 1}) }

// A method on a type of the prelude.
func (n Nat) double() Nat { n + n }

// Receivers with variables.
type Vec[A Type] inductive(n Nat) {
	Nil                     : Vec[A](0)
	Cons(x A, xs Vec[A](n)) : Vec[A](n + 1)
}

var (
	[A Type]
	[n Nat]
)

func (v Vec[A](n)) cons(x A) Vec[A](n + 1) { Vec.Cons(x, v) }

func two() Vec[Nat](2) { Vec.Nil[Nat].cons(1).cons(2) }

#eval Point{1, 2}.swap().sum()
#eval early
#eval (3).double()
#check Seq.push
#check Point.sum
#print Point.SwapSum
#print Vec.cons
#print two

// g(q).f() names the method f of a type the dependency order cannot see,
// so it counts as a call of every method f, Q.f included. The group is
// split by the calls that the bodies make: Q.f calls P.f, not itself.
type P2 struct {
	n Nat
}

type Q2 struct {
	n Nat
}

func (p P2) f() Nat { p.n }

func (q Q2) f() Nat { toP(q).f() }

func toP(q Q2) P2 { P2{q.n} }

#eval Q2{3}.f()

// Methods on an axiomatized sort, declared as axioms or definitions.
axiom Pt() Type

axiom Ln() Type

axiom (p Pt) On(l Ln) Prop

func (p Pt) Off(l Ln) Prop { !p.On(l) }

axiom (p Pt) Keep(l Ln, h p.On(l)) p.On(l)

theorem NotOff(p Pt, l Ln, h p.On(l)) !p.Off(l) {
	intro k
	exact k(p.Keep(l, h))
}

#check Pt.On
#check Pt.Keep

// An axiom method used before its declaration.
theorem EarlyUse(p Pt, l Ln, h p.Late(l)) p.Late(l) { exact h }

axiom (p Pt) Late(l Ln) Prop
