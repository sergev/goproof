package syntax

import (
	"math/big"
	"strings"
	"testing"
)

// Every constructor implements its sum type (doc/ast.asdl).
var (
	_ ImportName   = (*NamedImport)(nil)
	_ ImportName   = (*DotImport)(nil)
	_ Decl         = (*VarDecl)(nil)
	_ Decl         = (*FuncDecl)(nil)
	_ Decl         = (*TheoremDecl)(nil)
	_ Decl         = (*AxiomDecl)(nil)
	_ Decl         = (*TypeDecl)(nil)
	_ Decl         = (*InstanceDecl)(nil)
	_ Decl         = (*Directive)(nil)
	_ Decl         = (*BadDecl)(nil)
	_ VarSpec      = (*ExplicitVar)(nil)
	_ VarSpec      = (*ImplicitVar)(nil)
	_ TypeSpec     = (*Alias)(nil)
	_ TypeSpec     = (*Inductive)(nil)
	_ TypeSpec     = (*Struct)(nil)
	_ TypeSpec     = (*Interface)(nil)
	_ Field        = (*NamedField)(nil)
	_ Field        = (*EmbeddedField)(nil)
	_ Member       = (*Method)(nil)
	_ Member       = (*FieldMember)(nil)
	_ Else         = (*ElseIf)(nil)
	_ Else         = (*ElseBlock)(nil)
	_ LocalDecl    = (*Define)(nil)
	_ LocalDecl    = (*VarDef)(nil)
	_ SwitchClause = (*SwitchCase)(nil)
	_ SwitchClause = (*SwitchDefault)(nil)
	_ TacticCase   = (*CtorCase)(nil)
	_ TacticCase   = (*DefaultCase)(nil)
	_ Node         = (*SourceFile)(nil)
	_ Node         = (*CommentGroup)(nil)
	_ Node         = (*Ident)(nil)
	_ Node         = (*Path)(nil)
	_ Node         = (*Ctor)(nil)
	_ Node         = (*TacticBlock)(nil)
	_ Node         = (*CaseBlock)(nil)
	_ Node         = (*CalcStep)(nil)
	_ Node         = (*RewriteRule)(nil)
	_ Node         = (*Decreasing)(nil)
	_ Node         = (*Attribute)(nil)
	_ Expr         = (*ProofExpr)(nil)
	_ Level        = (*LevelParen)(nil)
	_ Pattern      = (*ParenPat)(nil)
	_ Tactic       = (*Omega)(nil)
)

// addDecl is "func add(m, n Nat) Nat { switch n { case Zero: m; case
// Succ(k): Succ(add(m, k)) } }", with positions left out.
func addDecl() *FuncDecl {
	id := func(s string) *Ident { return &Ident{Name: s} }
	name := func(s string) *Name { return &Name{Name: s} }
	return &FuncDecl{
		DeclCommon: DeclCommon{Attrs: []*Attribute{{Name: id("simp")}}},
		Name:       id("add"),
		Sig:        &Signature{Explicit: []*ParamDecl{{Names: []*Ident{id("m"), id("n")}, Type: name("Nat")}}},
		Result:     name("Nat"),
		Body: &Block{Value: &Switch{
			Scrutinees: []Expr{name("n")},
			Clauses: []SwitchClause{
				&SwitchCase{
					Alts: []*PatternRow{{Patterns: []Pattern{&NamePat{Name: &Path{Parts: []*Ident{id("Zero")}}}}}},
					Body: &Block{Value: name("m")},
				},
				&SwitchCase{
					Alts: []*PatternRow{{Patterns: []Pattern{&NamePat{
						Name: &Path{Parts: []*Ident{id("Nat"), id("Succ")}},
						Args: []Pattern{&NamePat{Name: &Path{Parts: []*Ident{id("k")}}}},
					}}}},
					Body: &Block{Value: &Call{Fun: name("Succ"), Args: []Expr{
						&Binary{Op: Add, X: name("m"), Y: &IntLit{Text: "0x1", Value: big.NewInt(1)}},
					}}},
				},
			},
		}},
	}
}

func TestDump(t *testing.T) {
	var b strings.Builder
	if err := Dump(&b, nil, addDecl()); err != nil {
		t.Fatal(err)
	}
	want := `FuncDecl
  Attrs:
    - Attribute
        Name: simp
  Name: add
  Sig: Signature
    Explicit:
      - ParamDecl
          Names:
            - m
            - n
          Type: Name
            Name: "Nat"
  Result: Name
    Name: "Nat"
  Body: Block
    Value: Switch
      Scrutinees:
        - Name
            Name: "n"
      Clauses:
        - SwitchCase
            Alts:
              - PatternRow
                  Patterns:
                    - NamePat
                        Name: Zero
            Body: Block
              Value: Name
                Name: "m"
        - SwitchCase
            Alts:
              - PatternRow
                  Patterns:
                    - NamePat
                        Name: Nat.Succ
                        Args:
                          - NamePat
                              Name: k
            Body: Block
              Value: Call
                Fun: Name
                  Name: "Succ"
                Args:
                  - Binary
                      Op: +
                      X: Name
                        Name: "m"
                      Y: IntLit
                        Text: "0x1"
                        Value: 1
`
	if got := b.String(); got != want {
		t.Errorf("got\n%s\nwant\n%s", got, want)
	}
}

func TestDumpPositions(t *testing.T) {
	fset := NewFileSet()
	f := fset.AddFile("a.gp", []byte("x + y"))
	e := &Binary{
		Span:  Span{f.Pos(0), f.Pos(5)},
		Op:    Add,
		OpPos: f.Pos(2),
		X:     &Name{Span{f.Pos(0), f.Pos(1)}, "x"},
		Y:     &Name{Span{f.Pos(4), f.Pos(5)}, "y"},
	}
	var b strings.Builder
	Dump(&b, fset, e)
	want := `Binary @1:1-1:6
  Op: +
  OpPos: 1:3
  X: Name @1:1-1:2
    Name: "x"
  Y: Name @1:5-1:6
    Name: "y"
`
	if got := b.String(); got != want {
		t.Errorf("got\n%s\nwant\n%s", got, want)
	}
}

func TestInspect(t *testing.T) {
	var names []string
	Inspect(addDecl(), func(n Node) bool {
		switch n := n.(type) {
		case *Name:
			names = append(names, n.Name)
		case *Ident:
			names = append(names, n.Name)
		case *Call:
			return false // skip Succ(m + 1)
		}
		return true
	})
	want := "simp add m n Nat Nat n Zero m Nat Succ k"
	if got := strings.Join(names, " "); got != want {
		t.Errorf("got  %s\nwant %s", got, want)
	}
}

func TestOperatorPrecedence(t *testing.T) {
	if Add.Precedence() != 5 || Pow.Precedence() != 8 || Iff.Precedence() != 0 {
		t.Error("wrong precedences")
	}
	if Implies.String() != "->" || Xor.String() != "~" || Compl.String() != "~" || Not.String() != "!" {
		t.Error("wrong operator spellings")
	}
}
