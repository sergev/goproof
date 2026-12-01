package syntax

import (
	"fmt"
	"strings"
	"testing"
)

// str renders an expression compactly, with every operation in
// parentheses, for tests.
func str(n any) string {
	switch x := n.(type) {
	case nil:
		return "<nil>"
	case *Name:
		return x.Name
	case *Hole:
		return "_"
	case *Sorry:
		return "sorry"
	case *IntLit:
		return x.Value.String()
	case *CharLit:
		return fmt.Sprintf("%q", x.Value)
	case *StringLit:
		return fmt.Sprintf("%q", x.Value)
	case *Prop:
		return "Prop"
	case *Type:
		if x.Level != nil {
			return "Type(" + str(x.Level) + ")"
		}
		return "Type"
	case *Sort:
		return "Sort(" + str(x.Level) + ")"
	case *Paren:
		return "[" + str(x.X) + "]"
	case *Select:
		return str(x.X) + "." + x.Sel.Name
	case *Bracket:
		var args []string
		for _, a := range x.Args {
			s := str(a.Value)
			if a.Key != nil {
				s = a.Key.Name + ": " + s
			}
			args = append(args, s)
		}
		return str(x.X) + "[" + strings.Join(args, ", ") + "]"
	case *Call:
		var args []string
		for _, a := range x.Args {
			args = append(args, str(a))
		}
		return str(x.Fun) + "(" + strings.Join(args, ", ") + ")"
	case *CompositeLit:
		var elems []string
		for _, e := range x.Elems {
			s := str(e.Value)
			if e.Key != nil {
				s = e.Key.Name + ": " + s
			}
			elems = append(elems, s)
		}
		t := ""
		if x.Type != nil {
			t = str(x.Type)
		}
		return t + "{" + strings.Join(elems, ", ") + "}"
	case *Unary:
		return "(" + x.Op.String() + str(x.X) + ")"
	case *Binary:
		return "(" + str(x.X) + " " + x.Op.String() + " " + str(x.Y) + ")"
	case *FuncType:
		return "(func" + str(x.Sig) + " " + str(x.Result) + ")"
	case *Forall:
		return "(forall" + str(x.Sig) + " " + str(x.Body) + ")"
	case *Exists:
		return "(exists" + params("(", x.Params, ")") + " " + str(x.Body) + ")"
	case *FuncLit:
		r := ""
		if x.Result != nil {
			r = " " + str(x.Result)
		}
		return "(func" + str(x.Sig) + r + " " + str(x.Body) + ")"
	case *Block:
		var parts []string
		for _, d := range x.Decls {
			parts = append(parts, str(d))
		}
		parts = append(parts, str(x.Value))
		return "{" + strings.Join(parts, "; ") + "}"
	case *Signature:
		s := ""
		if x.Implicit != nil {
			s = params("[", x.Implicit, "]")
		}
		return s + params("(", x.Explicit, ")")
	case *LevelNum:
		return x.Text
	case *LevelParam:
		return x.Name
	case *LevelAdd:
		return "(" + str(x.Base) + "+" + x.Text + ")"
	case *LevelMax:
		return "max(" + str(x.X) + ", " + str(x.Y) + ")"
	case *LevelIMax:
		return "imax(" + str(x.X) + ", " + str(x.Y) + ")"
	case *LevelParen:
		return "[" + str(x.X) + "]"
	}
	return fmt.Sprintf("<%T>", n)
}

func params(open string, list []*ParamDecl, close string) string {
	var ps []string
	for _, d := range list {
		var names []string
		for _, n := range d.Names {
			names = append(names, n.Name)
		}
		s := strings.Join(names, " ")
		if d.Type != nil {
			if s != "" {
				s += ":"
			}
			s += str(d.Type)
		}
		ps = append(ps, s)
	}
	return open + strings.Join(ps, ", ") + close
}

func parseExpr(src string) (Expr, string) {
	fset := NewFileSet()
	x, errs := ParseExpr(fset, "x.gp", []byte(src))
	var msgs []string
	for _, e := range errs {
		msgs = append(msgs, fmt.Sprintf("%d: %s", fset.Position(e.Pos).Column, e.Msg))
	}
	return x, strings.Join(msgs, "; ")
}

func TestExprs(t *testing.T) {
	tests := []struct{ src, want string }{
		// Precedence and associativity (§5.7).
		{"a + b * c", "(a + (b * c))"},
		{"a * b + c", "((a * b) + c)"},
		{"a - b - c", "((a - b) - c)"},
		{"a ~ b | c & d", "((a ~ b) | (c & d))"},
		{"a << b + c", "((a << b) + c)"},
		{"x^y^z", "(x ^ (y ^ z))"},
		{"-x^2", "(-(x ^ 2))"},
		{"x^-1", "(x ^ (-1))"},
		{"!a == b", "((!a) == b)"},
		{"~a", "(~a)"},
		{"a + b == c * d", "((a + b) == (c * d))"},
		{"a && b && c", "(a && (b && c))"},
		{"a || b && c", "(a || (b && c))"},
		{"a && b || c", "((a && b) || c)"},
		{"a == b && b == c", "((a == b) && (b == c))"},
		{"A -> B -> C", "(A -> (B -> C))"},
		{"A || B -> C", "((A || B) -> C)"},
		{"A -> B <-> C", "((A -> B) <-> C)"},
		{"a < b", "(a < b)"},
		{"a >= b", "(a >= b)"},
		{"(a == b) == c", "([(a == b)] == c)"},
		// Unicode spellings.
		{"a ≤ b ∧ ¬c → d ↔ e", "((((a <= b) && (!c)) -> d) <-> e)"},
		// Primary expressions.
		{"f(a, b)", "f(a, b)"},
		{"f()", "f()"},
		{"f(a)(b)", "f(a)(b)"},
		{"f(a,\n b,\n)", "f(a, b)"},
		{"xs.length()", "xs.length()"},
		{"nat.Add", "nat.Add"},
		{"length[Nat](xs)", "length[Nat](xs)"},
		{"Cons[_](x, xs)", "Cons[_](x, xs)"},
		{"fold[B: Nat](f, z, xs)", "fold[B: Nat](f, z, xs)"},
		{"ULift[v: 2](A)", "ULift[v: 2](A)"},
		{"Vec[A](n + 1)", "Vec[A]((n + 1))"},
		{"(A && B)(h)", "[(A && B)](h)"},
		// Literals.
		{"0xFF", "255"},
		{"'a'", "'a'"},
		{`"abc"`, `"abc"`},
		{"sorry", "sorry"},
		{"_", "_"},
		// Composite literals (§5.9).
		{"Point{1, 2}", "Point{1, 2}"},
		{"Point{x: 1, y: 2}", "Point{x: 1, y: 2}"},
		{"{h1, h2}", "{h1, h2}"},
		{"{x, hx, hy,}", "{x, hx, hy}"},
		{"Monoid[Nat]{Semigroup: s, one: 0}", "Monoid[Nat]{Semigroup: s, one: 0}"},
		{"nat.Pair{1, 2}", "nat.Pair{1, 2}"},
		{"f(Point{0, 0})", "f(Point{0, 0})"},
		// Universes (§5.2).
		{"Prop", "Prop"},
		{"Type", "Type"},
		{"Type(1)", "Type(1)"},
		{"Sort(u)", "Sort(u)"},
		{"Sort(u + 1)", "Sort((u+1))"},
		{"Sort(max(u, v + 2))", "Sort(max(u, (v+2)))"},
		{"Sort(imax(u, (v)))", "Sort(imax(u, [v]))"},
		{"Type -> Prop", "(Type -> Prop)"},
		// Function types (§5.3).
		{"func(n Nat) Vec[A](n)", "(func(n:Nat) Vec[A](n))"},
		{"func(x, y Nat, h x <= y) Nat", "(func(x y:Nat, h:(x <= y)) Nat)"},
		{"func(Nat, Nat) Bool", "(func(Nat, Nat) Bool)"},
		{"func(n Nat) n + 0 == n", "(func(n:Nat) ((n + 0) == n))"},
		{"func[A Type](xs List[A]) Nat", "(func[A:Type](xs:List[A]) Nat)"},
		{"func[M Monoid](xs List[M]) M", "(func[M:Monoid](xs:List[M]) M)"},
		{"func(A) func(B) C", "(func(A) (func(B) C))"},
		{"func(f func(A) B) C", "(func(f:(func(A) B)) C)"},
		{"func(_ Nat) Nat", "(func(_:Nat) Nat)"},
		{"func() Nat", "(func() Nat)"},
		{"A -> func(x B) C -> D", "(A -> (func(x:B) (C -> D)))"},
		// Quantifiers (§5.4).
		{"forall(n Nat) n + 0 == n", "(forall(n:Nat) ((n + 0) == n))"},
		{"forall[A Type](xs List[A]) xs == xs", "(forall[A:Type](xs:List[A]) (xs == xs))"},
		{"exists(n Nat) n > 0 && even(n)", "(exists(n:Nat) ((n > 0) && even(n)))"},
		{"exists(x, y Nat) x < y", "(exists(x y:Nat) (x < y))"},
		{"forall(x) P(x)", "(forall(x) P(x))"},
		{"exists(x, y) P(x)", "(exists(x, y) P(x))"},
		{"∀(ε ℝ) ε > 0 -> ∃(δ ℝ) δ > 0", "(forall(ε:ℝ) ((ε > 0) -> (exists(δ:ℝ) (δ > 0))))"},
		{"P && forall(x) Q(x)", "(P && (forall(x) Q(x)))"},
		// Function literals (§5.5).
		{"func(x Nat) Nat { x + 1 }", "(func(x:Nat) Nat {(x + 1)})"},
		{"func(x Nat) { x + 1 }", "(func(x:Nat) {(x + 1)})"},
		{"func(x) { x + 1 }", "(func(x) {(x + 1)})"},
		{"func[A Type](x A) A { x }", "(func[A:Type](x:A) A {x})"},
		{"func(x, y Nat) { x + y }", "(func(x y:Nat) {(x + y)})"},
		{"func(A) func(B) C { f }", "(func(A) (func(B) C) {f})"},
		{"func(x) { x }(3)", "(func(x) {x})(3)"},
		{"f(func(x) { x }, y)", "f((func(x) {x}), y)"},
	}
	for _, tt := range tests {
		x, errs := parseExpr(tt.src)
		if errs != "" {
			t.Errorf("%q: %s", tt.src, errs)
			continue
		}
		if got := str(x); got != tt.want {
			t.Errorf("%q:\ngot  %s\nwant %s", tt.src, got, tt.want)
		}
	}
}

func TestHeaderContexts(t *testing.T) {
	// In a header, '{' ends the expression, and func(…) R is a type.
	tests := []struct{ src, want string }{
		{"n {", "n"},
		{"add(n, Zero) == n {", "(add(n, Zero) == n)"},
		{"p == (Point{0, 0}) {", "(p == [Point{0, 0}])"},
		{"func(A) B {", "(func(A) B)"},
		{"func(n Nat) P(n) {", "(func(n:Nat) P(n))"},
		{"f(Point{1, 2}) {", "f(Point{1, 2})"},
		{"(func(x) { x }) {", "[(func(x) {x})]"},
	}
	for _, tt := range tests {
		var p parser
		fset := NewFileSet()
		p.init(fset.AddFile("x.gp", []byte(tt.src)))
		x := p.headerExpr()
		if p.tok != LBRACE || len(p.errors) > 0 {
			t.Errorf("%q: stopped at %s, errors %v", tt.src, p.tok, p.errors)
		}
		if got := str(x); got != tt.want {
			t.Errorf("%q:\ngot  %s\nwant %s", tt.src, got, tt.want)
		}
	}
}

func TestExprErrors(t *testing.T) {
	tests := []struct{ src, want string }{
		{"a == b == c", "8: comparison operators do not associate: use parentheses or &&"},
		{"a < b <= c", "7: comparison operators do not associate: use parentheses or &&"},
		{"A <-> B <-> C", "9: <-> does not associate: use parentheses"},
		{"func(a, b Nat, Nat) Nat", "16: mixed named and unnamed parameters"},
		{"func(a, b) Nat", ""},
		{"func(a Nat, b) Nat", "13: mixed named and unnamed parameters"},
		{"idf[A: Nat, Nat](0)", "13: mixed positional and keyed bracket arguments"},
		{"func[Type](x) x", "5: bracket parameters must be named"},
		{"f(a b)", "5: unexpected name b, expected )"},
		{"f(a\n)", "4: unexpected newline in argument list; possibly missing comma or )"},
		{"Sort", "5: unexpected EOF, expected ( after Sort"},
		{"Type(max(u))", "11: unexpected ), expected ,"},
		{"1 +", "4: unexpected EOF, expected expression"},
		{"x[]", "3: empty bracket arguments"},
		{"a b", "3: unexpected name b, expected end of expression"},
	}
	for _, tt := range tests {
		_, errs := parseExpr(tt.src)
		if errs != tt.want {
			t.Errorf("%q:\ngot  %s\nwant %s", tt.src, errs, tt.want)
		}
	}
}
