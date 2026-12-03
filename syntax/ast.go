package syntax

import "math/big"

// The AST, as defined in doc/ast.asdl. Keep the two in sync.

// A Node is a node of the AST.
type Node interface {
	Pos() Pos // first byte
	End() Pos // byte after the node
}

// A Span is the source range of a node: the attributes pos and end of
// doc/ast.asdl.
type Span struct {
	From, To Pos
}

func (s Span) Pos() Pos { return s.From }
func (s Span) End() Pos { return s.To }

// Packages and files (§6.1)

// A Package is the files of a package, in order of their names.
type Package struct {
	Name  string
	Files []*SourceFile
}

// A SourceFile is a parsed file. Comments holds every comment of the file
// in source order, including doc comments, which are also attached to the
// nodes they document.
type SourceFile struct {
	Span
	Filename string
	Doc      *CommentGroup
	Package  Pos // the keyword
	Name     *Ident
	Imports  []*ImportDecl
	Decls    []Decl
	Comments []*CommentGroup
}

// An ImportDecl is "import spec" or "import ( specs )".
type ImportDecl struct {
	Span
	Specs   []*ImportSpec
	Grouped bool
}

type ImportSpec struct {
	Span
	Doc      *CommentGroup
	Name     ImportName // or nil
	PathPos  Pos
	PathText string // as written
	Path     string // decoded
}

type ImportName interface {
	Node
	importName()
}

type (
	// NamedImport is "import n "p""; _ is a name.
	NamedImport struct {
		Span
		Name *Ident
	}
	DotImport struct{ Span } // import . "p"
)

func (*NamedImport) importName() {}
func (*DotImport) importName()   {}

// Declarations (§6)

// A Decl is a top-level declaration or directive.
type Decl interface {
	Node
	Common() *DeclCommon
}

// DeclCommon holds what all declarations have. Doc and Attrs are empty
// for Directive and BadDecl.
type DeclCommon struct {
	Span
	Doc   *CommentGroup
	Attrs []*Attribute
}

func (d *DeclCommon) Common() *DeclCommon { return d }

type (
	VarDecl struct {
		DeclCommon
		Specs   []VarSpec
		Grouped bool // var ( … )
	}

	FuncDecl struct {
		DeclCommon
		Recv       *Receiver // or nil
		Name       *Ident
		Sig        *Signature
		Result     Expr
		Decreasing *Decreasing // or nil
		Body       *Block
	}

	TheoremDecl struct {
		DeclCommon
		Recv       *Receiver // or nil
		Name       *Ident
		Sig        *Signature
		Statement  Expr
		Decreasing *Decreasing // or nil
		Body       *TacticBlock
	}

	AxiomDecl struct {
		DeclCommon
		Recv *Receiver // or nil
		Name *Ident
		Sig  *Signature
		Type Expr
	}

	TypeDecl struct {
		DeclCommon
		Name   *Ident
		Params []*ParamDecl // bracket parameters
		Rbrack Pos          // if Params is given
		Spec   TypeSpec
	}

	InstanceDecl struct {
		DeclCommon
		Name    *Ident
		Params  []*ParamDecl // bracket parameters
		Rbrack  Pos          // if Params is given
		Type    Expr
		Lbrace  Pos
		Members []*Element
	}

	// Directive is "#name arg" (§6.11).
	Directive struct {
		DeclCommon
		Name *Ident // without '#'
		Arg  Expr   // or nil
	}

	// BadDecl is a declaration skipped after a syntax error.
	BadDecl struct {
		DeclCommon
	}
)

// An Attribute is "@name" or "@name(args)" (§6.10).
type Attribute struct {
	Span
	Name *Ident // without '@'
	Args []Expr
}

// A Comment is a line or general comment, with its markers.
type Comment struct {
	Span
	Text string
}

// A CommentGroup is a sequence of comments with no blank line between them.
type CommentGroup struct {
	List []*Comment
}

func (g *CommentGroup) Pos() Pos { return g.List[0].Pos() }
func (g *CommentGroup) End() Pos { return g.List[len(g.List)-1].End() }

// Names and parameters

// An Ident is an identifier in a binding or selecting position.
type Ident struct {
	NamePos Pos
	Name    string
}

func (x *Ident) Pos() Pos { return x.NamePos }
func (x *Ident) End() Pos { return x.NamePos + Pos(len(x.Name)) }

// A Path is a dotted name: List.append.
type Path struct {
	Parts []*Ident
}

func (p *Path) Pos() Pos { return p.Parts[0].Pos() }
func (p *Path) End() Pos { return p.Parts[len(p.Parts)-1].End() }

// A Signature is "[implicit](explicit)" (§5.3).
type Signature struct {
	Implicit []*ParamDecl
	Rbrack   Pos // of the implicit parameters, if any
	Explicit []*ParamDecl
	Rparen   Pos
}

// A ParamDecl is "x, y Nat" (names and a type), "Nat" (a type only), or
// "x" (a name only, in quantifiers and function literals). In brackets,
// "u, v Level" declares level parameters: Level is set and Type is nil.
type ParamDecl struct {
	Names []*Ident
	Type  Expr // or nil
	Level bool
}

type VarSpec interface {
	Node
	varSpec()
}

type (
	// ExplicitVar is "var x, y Nat".
	ExplicitVar struct {
		Span
		Doc   *CommentGroup
		Names []*Ident
		Type  Expr
	}
	// ImplicitVar is "var [A Type]".
	ImplicitVar struct {
		Span
		Doc    *CommentGroup
		Params []*ParamDecl
	}
)

func (*ExplicitVar) varSpec() {}
func (*ImplicitVar) varSpec() {}

// A Receiver is "(xs List[A])".
type Receiver struct {
	Name *Ident
	Type Expr
}

// Decreasing is "decreasing measure" or "decreasing measure proof { … }".
type Decreasing struct {
	Span
	Measure Expr
	Proof   *TacticBlock // or nil
}

type TypeSpec interface {
	Node
	typeSpec()
}

type (
	Alias struct {
		Span
		Type Expr
	}
	Inductive struct {
		Span
		Indices  []*ParamDecl
		Rparen   Pos  // if Indices is given
		Universe Expr // or nil
		Ctors    []*Ctor
	}
	Struct struct {
		Span
		Universe Expr // or nil
		Fields   []Field
	}
	Interface struct {
		Span
		Universe Expr // or nil
		Members  []Member
	}
)

func (*Alias) typeSpec()     {}
func (*Inductive) typeSpec() {}
func (*Struct) typeSpec()    {}
func (*Interface) typeSpec() {}

// A Ctor is "Cons[k Nat](x A, xs Vec[A](k)) : Vec[A](k + 1)".
type Ctor struct {
	Span
	Doc      *CommentGroup
	Name     *Ident
	Implicit []*ParamDecl
	Rbrack   Pos // if Implicit is given
	Fields   []*ParamDecl
	Rparen   Pos  // if Fields is given
	Result   Expr // or nil
}

type Field interface {
	Node
	field()
}

type (
	// NamedField is "x, y Int".
	NamedField struct {
		Span
		Doc   *CommentGroup
		Names []*Ident
		Type  Expr
	}
	// EmbeddedField is "Semigroup[M]".
	EmbeddedField struct {
		Span
		Doc  *CommentGroup
		Type Expr
	}
)

func (*NamedField) field()    {}
func (*EmbeddedField) field() {}

type Member interface {
	Node
	member()
}

type (
	// Method is "mulOne(a M) P".
	Method struct {
		Doc    *CommentGroup
		Name   *Ident
		Sig    *Signature
		Result Expr
	}
	// FieldMember is "one M" or an embedded interface.
	FieldMember struct {
		Field Field
	}
)

func (m *Method) Pos() Pos      { return m.Name.Pos() }
func (m *Method) End() Pos      { return m.Result.End() }
func (m *FieldMember) Pos() Pos { return m.Field.Pos() }
func (m *FieldMember) End() Pos { return m.Field.End() }

func (*Method) member()      {}
func (*FieldMember) member() {}

// Terms (§5)

type Expr interface {
	Node
	expr()
}

type (
	Name struct {
		Span
		Name string
	}
	Hole  struct{ Span } // _
	Sorry struct{ Span }
	// Ellipsis is "...", the last argument of a call: the remaining
	// arguments are holes, and those that are proofs are proved (§5.4).
	Ellipsis struct{ Span }

	IntLit struct {
		Span
		Text  string
		Value *big.Int
	}
	CharLit struct {
		Span
		Text  string
		Value rune
	}
	StringLit struct {
		Span
		Text  string
		Value string
	}

	Prop struct{ Span }
	Type struct {
		Span
		Level Level // or nil
	}
	Sort struct {
		Span
		Level Level
	}

	Paren struct {
		Span
		X Expr
	}
	// Select is "x.sel".
	Select struct {
		Span
		X   Expr
		Sel *Ident
	}
	// Bracket is "x[args]": instantiation or index notation (§5.6).
	Bracket struct {
		Span
		X      Expr
		Lbrack Pos
		Args   []*TypeArg
	}
	// Call is "fun(args)": application or conversion (§5.6).
	Call struct {
		Span
		Fun    Expr
		Lparen Pos
		Args   []Expr
	}
	// CompositeLit is "Type{elems}", or "{elems}" with Type nil (§5.9).
	CompositeLit struct {
		Span
		Type   Expr // or nil
		Lbrace Pos
		Elems  []*Element
	}

	Unary struct {
		Span
		Op UnaryOp
		X  Expr
	}
	Binary struct {
		Span
		Op    BinaryOp
		OpPos Pos
		X, Y  Expr
	}

	FuncType struct {
		Span
		Sig    *Signature
		Result Expr
	}
	Forall struct {
		Span
		Sig  *Signature
		Body Expr
	}
	Exists struct {
		Span
		Params []*ParamDecl
		Rparen Pos
		Body   Expr
	}
	FuncLit struct {
		Span
		Sig    *Signature
		Result Expr // or nil
		Body   *Block
	}

	// If is "if [name :=] cond then else else" (§5.11).
	If struct {
		Span
		Name    *Ident // or nil
		Cond    Expr
		Then    *Block
		ElsePos Pos
		Else    Else
	}
	Switch struct {
		Span
		Scrutinees []Expr
		Lbrace     Pos
		Clauses    []SwitchClause
	}

	// ProofExpr is "proof { … }" (§5.13).
	ProofExpr struct {
		Span
		Block *TacticBlock
	}
)

func (*Name) expr()         {}
func (*Hole) expr()         {}
func (*Sorry) expr()        {}
func (*Ellipsis) expr()     {}
func (*IntLit) expr()       {}
func (*CharLit) expr()      {}
func (*StringLit) expr()    {}
func (*Prop) expr()         {}
func (*Type) expr()         {}
func (*Sort) expr()         {}
func (*Paren) expr()        {}
func (*Select) expr()       {}
func (*Bracket) expr()      {}
func (*Call) expr()         {}
func (*CompositeLit) expr() {}
func (*Unary) expr()        {}
func (*Binary) expr()       {}
func (*FuncType) expr()     {}
func (*Forall) expr()       {}
func (*Exists) expr()       {}
func (*FuncLit) expr()      {}
func (*If) expr()           {}
func (*Switch) expr()       {}
func (*ProofExpr) expr()    {}

// Levels (§5.2)

type Level interface {
	Node
	level()
}

type (
	LevelNum struct {
		Span
		Text  string
		Value int
	}
	LevelParam struct {
		Span
		Name string
	}
	// LevelAdd is "base + offset".
	LevelAdd struct {
		Span
		Base   Level
		Text   string
		Offset int
	}
	LevelMax struct {
		Span
		X, Y Level
	}
	LevelIMax struct {
		Span
		X, Y Level
	}
	LevelParen struct {
		Span
		X Level
	}
)

func (*LevelNum) level()   {}
func (*LevelParam) level() {}
func (*LevelAdd) level()   {}
func (*LevelMax) level()   {}
func (*LevelIMax) level()  {}
func (*LevelParen) level() {}

// UnaryOp is a unary operator.
type UnaryOp int

const (
	Neg   UnaryOp = iota // -
	Not                  // !
	Compl                // ~
)

// BinaryOp is a binary operator, in order of precedence (§5.7).
type BinaryOp int

const (
	Pow     BinaryOp = iota // ^
	Mul                     // *
	Div                     // /
	Mod                     // %
	Shl                     // <<
	Shr                     // >>
	BitAnd                  // &
	Add                     // +
	Sub                     // -
	BitOr                   // |
	Xor                     // ~
	Eq                      // ==
	Ne                      // !=
	Lt                      // <
	Le                      // <=
	Gt                      // >
	Ge                      // >=
	And                     // &&
	Or                      // ||
	Implies                 // ->
	Iff                     // <->
)

var unaryTokens = [...]Token{Neg: SUB, Not: NOT, Compl: TILDE}

var binaryTokens = [...]Token{
	Pow: POW, Mul: MUL, Div: QUO, Mod: REM, Shl: SHL, Shr: SHR, BitAnd: AND,
	Add: ADD, Sub: SUB, BitOr: OR, Xor: TILDE,
	Eq: EQL, Ne: NEQ, Lt: LSS, Le: LEQ, Gt: GTR, Ge: GEQ,
	And: LAND, Or: LOR, Implies: ARROW, Iff: IFF,
}

// Token returns the operator's token.
func (op UnaryOp) Token() Token  { return unaryTokens[op] }
func (op BinaryOp) Token() Token { return binaryTokens[op] }

func (op UnaryOp) String() string  { return op.Token().String() }
func (op BinaryOp) String() string { return op.Token().String() }

// Precedence returns the operator's precedence (§5.7).
func (op BinaryOp) Precedence() int { return op.Token().Precedence() }

// TypeArg is "value" or "key: value" in brackets (§5.6).
type TypeArg struct {
	Key   *Ident // or nil
	Value Expr
}

// Element is "value" or "key: value" in a composite literal (§5.9).
type Element struct {
	Key   *Ident // or nil
	Value Expr
}

type Else interface {
	Node
	elseNode()
}

type (
	ElseIf    struct{ If *If }       // else if …
	ElseBlock struct{ Block *Block } // else { … }
)

func (e *ElseIf) Pos() Pos    { return e.If.Pos() }
func (e *ElseIf) End() Pos    { return e.If.End() }
func (e *ElseBlock) Pos() Pos { return e.Block.Pos() }
func (e *ElseBlock) End() Pos { return e.Block.End() }

func (*ElseIf) elseNode()    {}
func (*ElseBlock) elseNode() {}

// Blocks (§5.10)

// A Block is local definitions followed by a value. The case body of a
// switch is a Block without braces.
type Block struct {
	Span
	Decls []LocalDecl
	Value Expr
}

type LocalDecl interface {
	Node
	localDecl()
}

type (
	// Define is "a, b := e1, e2", or "a, ... := e" with Rest at "...".
	Define struct {
		Span
		Names  []*Ident
		Rest   Pos // or NoPos
		Values []Expr
	}
	// VarDef is "var x T = e".
	VarDef struct {
		Span
		Names  []*Ident
		Type   Expr
		Values []Expr
	}
)

func (*Define) localDecl() {}
func (*VarDef) localDecl() {}

// Switch and patterns (§5.11)

type SwitchClause interface {
	Node
	switchClause()
}

type (
	// SwitchCase is "case p, q | r, s: body".
	SwitchCase struct {
		Span
		Alts  []*PatternRow
		Colon Pos
		Body  *Block
	}
	// SwitchDefault is "default: body".
	SwitchDefault struct {
		Span
		Colon Pos
		Body  *Block
	}
)

func (*SwitchCase) switchClause()    {}
func (*SwitchDefault) switchClause() {}

// A PatternRow has one pattern per scrutinee.
type PatternRow struct {
	Patterns []Pattern
}

type Pattern interface {
	Node
	pattern()
}

type (
	WildPat struct{ Span } // _
	IntPat  struct {
		Span
		Text  string
		Value *big.Int
	}
	CharPat struct {
		Span
		Text  string
		Value rune
	}
	StringPat struct {
		Span
		Text  string
		Value string
	}
	// NamePat is "x", "Zero", or "Cons[k](x, t)".
	NamePat struct {
		Span
		Name     *Path
		Implicit []*PatternArg
		Args     []Pattern
	}
	// AnonPat is "{p, q}".
	AnonPat struct {
		Span
		Elems []Pattern
	}
	// AddPat is "base + offset".
	AddPat struct {
		Span
		Base   Pattern
		Text   string
		Offset *big.Int
	}
	ParenPat struct {
		Span
		X Pattern
	}
)

func (*WildPat) pattern()   {}
func (*IntPat) pattern()    {}
func (*CharPat) pattern()   {}
func (*StringPat) pattern() {}
func (*NamePat) pattern()   {}
func (*AnonPat) pattern()   {}
func (*AddPat) pattern()    {}
func (*ParenPat) pattern()  {}

// PatternArg is "[k]" or "[n: k]" in a pattern.
type PatternArg struct {
	Key     *Ident // or nil
	Pattern Pattern
}

// Tactics (§7)

// A TacticBlock is "{ tactics }". Its closing brace, at End()-1, locates
// unsolved goals.
type TacticBlock struct {
	Span
	Tactics []Tactic
}

type Tactic interface {
	Node
	tactic()
}

type (
	// Local is a local definition (§7.3).
	Local struct {
		Span
		Decl LocalDecl
	}
	Intro struct {
		Span
		Patterns []Pattern
	}
	Exact struct {
		Span
		E Expr
	}
	Apply struct {
		Span
		E Expr
	}
	Rfl     struct{ Span }
	Rewrite struct {
		Span
		Rules []*RewriteRule
		At    *Location // or nil
	}
	Show struct {
		Span
		E Expr
	}
	Constructor  struct{ Span }
	Left         struct{ Span }
	Right        struct{ Span }
	ExistsTactic struct {
		Span
		Witnesses []Expr
	}
	Assumption    struct{ Span }
	Contradiction struct{ Span }
	Exfalso       struct{ Span }
	Unfold        struct {
		Span
		Names []*Path
		At    *Location // or nil
	}
	Revert struct {
		Span
		Names []*Ident
	}
	Clear struct {
		Span
		Names []*Ident
	}
	// Rename is "rename Old as New".
	Rename struct {
		Span
		Old, New *Ident
	}
	// Specialize is "specialize h(a, b)": App is the application.
	Specialize struct {
		Span
		App Expr
	}
	// Generalize is "generalize E == Var" or "… as Hyp".
	Generalize struct {
		Span
		E   Expr
		Var *Ident
		Hyp *Ident // or nil
	}
	// Subst is "subst h" or "subst x".
	Subst struct {
		Span
		Name *Ident
	}
	// Injection is "injection Hyp" or "… as names".
	Injection struct {
		Span
		Hyp   *Ident
		Names []*Ident
	}
	Funext struct {
		Span
		Names []*Ident
	}
	Trace       struct{ Span }
	SorryTactic struct{ Span }
	Cases       struct {
		Span
		E     Expr
		Block *CaseBlock // or nil
	}
	Induction struct {
		Span
		Var          *Ident
		Using        Expr // the eliminator, or nil
		Generalizing []*Ident
		Block        *CaseBlock // or nil
	}
	Calc struct {
		Span
		Steps []*CalcStep
	}
	// Focus is "{ tactics }" (§7.7).
	Focus struct {
		Span
		Block *TacticBlock
	}
	// Try is "try block" or "try block else orElse", where orElse is a
	// Try or a Focus.
	Try struct {
		Span
		Block  *TacticBlock
		OrElse Tactic // or nil
	}
	For struct {
		Span
		Block *TacticBlock
	}
	// IfTactic is "if [name :=] cond then else else", a case split on a
	// decidable condition, where else is an IfTactic or a Focus.
	IfTactic struct {
		Span
		Name    *Ident // or nil
		Cond    Expr
		Then    *TacticBlock
		ElsePos Pos
		Else    Tactic
	}
	All struct {
		Span
		Block *TacticBlock
	}
	// Simp is "simp", "simp?", with "only", "*", lemmas, and a location
	// (§7.8). Star is the position of "*", which the formatter prints
	// first.
	Simp struct {
		Span
		Suggest bool // simp?
		Only    bool
		Star    Pos // or NoPos
		Lemmas  []Expr
		At      *Location // or nil
	}
	Decide struct{ Span }
	Omega  struct{ Span }
	Ring   struct{ Span }
	// Linarith is "linarith" or "linarith h1, h2" (§7.8).
	Linarith struct {
		Span
		Facts []Expr
	}
	// Auto is "auto", "auto f, g", or "auto(depth: 8) f, g": a search
	// (§7.8).
	Auto struct {
		Span
		Options []*AutoOption
		Lemmas  []Expr
	}
	// Saturate is "saturate", "saturate f, g", or "saturate(depth: 4)":
	// forward reasoning with the @forward rules and the lemmas (§7.8).
	Saturate struct {
		Span
		Options []*AutoOption
		Lemmas  []Expr
	}
)

// AutoOption is an option of auto or saturate: "depth: 8".
type AutoOption struct {
	Span
	Key   *Ident
	Value Expr
}

// AutoOptions are the keys of auto's options.
var AutoOptions = []string{"depth"}

func (*Local) tactic()         {}
func (*Intro) tactic()         {}
func (*Exact) tactic()         {}
func (*Apply) tactic()         {}
func (*Rfl) tactic()           {}
func (*Rewrite) tactic()       {}
func (*Show) tactic()          {}
func (*Constructor) tactic()   {}
func (*Left) tactic()          {}
func (*Right) tactic()         {}
func (*ExistsTactic) tactic()  {}
func (*Assumption) tactic()    {}
func (*Contradiction) tactic() {}
func (*Exfalso) tactic()       {}
func (*Unfold) tactic()        {}
func (*Revert) tactic()        {}
func (*Clear) tactic()         {}
func (*Rename) tactic()        {}
func (*Specialize) tactic()    {}
func (*Generalize) tactic()    {}
func (*Subst) tactic()         {}
func (*Injection) tactic()     {}
func (*Funext) tactic()        {}
func (*Trace) tactic()         {}
func (*SorryTactic) tactic()   {}
func (*Cases) tactic()         {}
func (*Induction) tactic()     {}
func (*Calc) tactic()          {}
func (*Focus) tactic()         {}
func (*Try) tactic()           {}
func (*For) tactic()           {}
func (*IfTactic) tactic()      {}
func (*All) tactic()           {}
func (*Simp) tactic()          {}
func (*Decide) tactic()        {}
func (*Omega) tactic()         {}
func (*Ring) tactic()          {}
func (*Linarith) tactic()      {}
func (*Auto) tactic()          {}
func (*Saturate) tactic()      {}

// RewriteRule is "rule" or "<-rule".
// A Location is "at *", or "at" a list of hypotheses and |- (§7.8).
type Location struct {
	Span
	All   bool // at *
	Items []*LocationItem
}

// A LocationItem is a hypothesis, or the target, |-, when Name is nil.
type LocationItem struct {
	Span
	Name *Ident
}

// Hyps returns the names of the hypotheses of a location.
func (l *Location) Hyps() []*Ident {
	var hs []*Ident
	if l != nil {
		for _, it := range l.Items {
			if it.Name != nil {
				hs = append(hs, it.Name)
			}
		}
	}
	return hs
}

// Target reports whether a location names the target: no location, at *,
// or |- among its items.
func (l *Location) Target() bool {
	if l == nil || l.All {
		return true
	}
	for _, it := range l.Items {
		if it.Name == nil {
			return true
		}
	}
	return false
}

type RewriteRule struct {
	Span
	Reverse bool
	Rule    Expr
}

// A CaseBlock is the "{ cases }" of cases or induction (§7.5).
type CaseBlock struct {
	Span
	Cases []TacticCase
}

type TacticCase interface {
	Node
	tacticCase()
}

type (
	// CtorCase is "case Succ(k, ih): body".
	CtorCase struct {
		Span
		Ctor  *Ident
		Names []*Ident
		Colon Pos
		Body  []Tactic
	}
	// DefaultCase is "default: body".
	DefaultCase struct {
		Span
		Colon Pos
		Body  []Tactic
	}
)

func (*CtorCase) tacticCase()    {}
func (*DefaultCase) tacticCase() {}

// CalcStep is "relation : proof" (§7.6).
type CalcStep struct {
	Span
	Relation Expr
	Colon    Pos
	Proof    Expr
}
