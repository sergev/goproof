// errorcheck

package p

axiom Pt() Type

axiom (p Pt) Red() Prop

axiom (p Pt) Blue() Prop

@forward
axiom RedBlue(p Pt, h p.Red()) p.Blue()

@forward // ERROR "conclusion of a rule may not be exists"
axiom Some(p Pt, h p.Red()) exists(q Pt) q.Blue()

@forward // ERROR "@forward applies only to theorems and axioms"
func f() Nat { 0 }

@forward(1) // ERROR "@forward takes no arguments"
axiom Other(p Pt) p.Blue()

theorem Missing(a Pt, h a.Blue()) a.Red() {
	saturate // ERROR "saturate could not prove Pt.Red.a."
}

theorem Exists(a Pt, h a.Red()) exists(q Pt) q.Blue() {
	saturate // ERROR "saturate could not prove"
}

theorem Depth(a Pt, h a.Red()) a.Blue() {
	saturate(depth: 9) // ERROR "depth must be a literal from 0 to 8"
}
