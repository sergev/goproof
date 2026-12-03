// Messy input: odd spacing, Unicode, comments everywhere.



package messy
import "std/nat"


// f does things.
func f( x ℕ ,y ℕ )   ℕ{
    // leading comment
    a:=x+y*2     // trailing
    b ,c := a,a


    if a≤b {a} else {b}
}
type T struct{
  short ℕ // one
  muchlonger ℕ    // two
}
theorem Thm(n ℕ) ∀(m ℕ) n+m == m+n {
  induction n{
  case Zero: simp
  case Succ(k,ih):
      rewrite ih ; rfl
  }
}
instance I M[ℕ]{a:1,b:2}
#eval f(1,2)    // 7
/* a general
   comment */

axiom  (p   Point)   OnLine(L  Line)  Prop
