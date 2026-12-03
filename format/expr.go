package format

import (
	"goproof/syntax"
)

// Expressions.

func (p *printer) expr(x syntax.Expr) { p.expr1(x, 1) }

// expr1 writes x at nesting depth, which decides the spacing of binary
// operators as in go/printer: at depth 1 most operators get blanks, deeper
// fewer.
func (p *printer) expr1(x syntax.Expr, depth int) {
	p.at(x.Pos())
	switch x := x.(type) {
	case *syntax.Name:
		p.write(x.Name)
	case *syntax.Hole:
		p.write("_")
	case *syntax.Sorry:
		p.write("sorry")
	case *syntax.Ellipsis:
		p.write("...")
	case *syntax.IntLit:
		p.write(x.Text)
	case *syntax.CharLit:
		p.write(x.Text)
	case *syntax.StringLit:
		p.write(x.Text)
	case *syntax.Prop:
		p.write("Prop")
	case *syntax.Type:
		p.write("Type")
		if x.Level != nil {
			p.write("(")
			p.level(x.Level)
			p.write(")")
		}
	case *syntax.Sort:
		p.write("Sort(")
		p.level(x.Level)
		p.write(")")
	case *syntax.Paren:
		p.write("(")
		p.expr1(x.X, max(depth-1, 1))
		p.write(")")
	case *syntax.Select:
		p.expr1(x.X, depth)
		p.write("." + x.Sel.Name)
	case *syntax.Bracket:
		p.expr1(x.X, depth)
		p.write("[")
		for i, a := range x.Args {
			if i > 0 {
				p.write(", ")
			}
			if a.Key != nil {
				p.write(a.Key.Name + ": ")
			}
			p.expr1(a.Value, depth+1)
		}
		p.write("]")
	case *syntax.Call:
		p.expr1(x.Fun, depth)
		if len(x.Args) > 1 {
			depth++
		}
		p.list(x.Lparen, "(", x.Args, ")", x.End(), depth)
	case *syntax.CompositeLit:
		if x.Type != nil {
			p.expr1(x.Type, depth)
		}
		p.elements(x.Lbrace, x.Elems, x.End())
	case *syntax.Unary:
		p.write(x.Op.String())
		p.expr1(x.X, depth)
	case *syntax.Binary:
		p.binary(x, cutoff(x, depth), depth, false)
	case *syntax.FuncType:
		p.write("func")
		p.signature(x.Sig)
		p.write(" ")
		p.expr1(x.Result, depth)
	case *syntax.Forall:
		p.write("forall")
		p.signature(x.Sig)
		p.write(" ")
		p.expr1(x.Body, depth)
	case *syntax.Exists:
		p.write("exists")
		p.params("(", x.Params, ")", x.Rparen)
		p.write(" ")
		p.expr1(x.Body, depth)
	case *syntax.FuncLit:
		p.write("func")
		p.signature(x.Sig)
		if x.Result != nil {
			p.write(" ")
			p.expr(x.Result)
		}
		p.write(" ")
		p.block(x.Body)
	case *syntax.If:
		p.ifExpr(x)
	case *syntax.Switch:
		p.switchExpr(x)
	case *syntax.ProofExpr:
		p.write("proof ")
		p.tacticBlock(x.Block)
	}
	p.mark(x.End())
}

// binary writes a binary expression. Operators below cutoff get blanks;
// ^ never does. Line breaks after operators of one chain, as a && b && c,
// indent its continuation lines once: cont reports that x continues a
// chain whose lines are indented already.
func (p *printer) binary(x *syntax.Binary, cutoff, depth int, cont bool) {
	prec := x.Op.Precedence()
	p.operand(x.X, prec, cutoff, depth, cont)
	blank := prec < cutoff && x.Op != syntax.Pow
	if blank {
		p.write(" ")
	}
	p.write(x.Op.String())
	if !p.sameLine(x.OpPos, x.Y.Pos()) {
		// Keep a line break after the operator.
		p.mark(x.OpPos)
		if !cont {
			p.indent++
			defer func() { p.indent-- }()
		}
		p.linebreak(x.Y.Pos(), true)
		p.operand(x.Y, prec, cutoff, depth+1, true)
		return
	}
	if blank {
		p.write(" ")
	}
	p.operand(x.Y, prec, cutoff, depth+1, cont)
}

// operand writes an operand of a binary operator of precedence prec. An
// operand with the same cutoff continues the expression, and its chain.
func (p *printer) operand(x syntax.Expr, prec, cutoff, depth int, cont bool) {
	if b, ok := x.(*syntax.Binary); ok && b.Op.Precedence() == prec {
		p.at(b.Pos())
		p.binary(b, cutoff, depth, cont)
		p.mark(b.End())
		return
	}
	if b, ok := x.(*syntax.Binary); ok {
		p.at(b.Pos())
		p.binary(b, cutoff, depth+1, false)
		p.mark(b.End())
		return
	}
	p.expr1(x, depth)
}

// cutoff returns the precedence below which binary operators get blanks
// (go/printer's rule): multiplications lose them in sums, and both lose
// them in deeper expressions such as arguments.
func cutoff(x *syntax.Binary, depth int) int {
	hasAdd, hasMul, problem := walkBinary(x)
	switch {
	case problem:
		return 7
	case hasAdd && hasMul:
		if depth == 1 {
			return 6
		}
		return 5
	case depth == 1:
		return 7
	}
	return 5
}

const (
	addPrec = 5
	mulPrec = 6
)

func walkBinary(x *syntax.Binary) (hasAdd, hasMul, problem bool) {
	switch x.Op.Precedence() {
	case addPrec:
		hasAdd = true
	case mulPrec:
		hasMul = true
	}
	for _, y := range []syntax.Expr{x.X, x.Y} {
		switch y := y.(type) {
		case *syntax.Binary:
			if y.Op.Precedence() >= x.Op.Precedence() {
				a, m, pr := walkBinary(y)
				hasAdd, hasMul, problem = hasAdd || a, hasMul || m, problem || pr
			}
		case *syntax.Unary:
			if y == x.Y && (x.Op.String() == y.Op.String() || x.Op == syntax.Add && y.Op == syntax.Neg) {
				problem = true // a - -b, a ~ ~b
			}
		}
	}
	return
}

func (p *printer) level(l syntax.Level) {
	switch l := l.(type) {
	case *syntax.LevelNum:
		p.write(l.Text)
	case *syntax.LevelParam:
		p.write(l.Name)
	case *syntax.LevelAdd:
		p.level(l.Base)
		p.write(" + " + l.Text)
	case *syntax.LevelMax:
		p.write("max(")
		p.level(l.X)
		p.write(", ")
		p.level(l.Y)
		p.write(")")
	case *syntax.LevelIMax:
		p.write("imax(")
		p.level(l.X)
		p.write(", ")
		p.level(l.Y)
		p.write(")")
	case *syntax.LevelParen:
		p.write("(")
		p.level(l.X)
		p.write(")")
	}
}

func exprNodes(list []syntax.Expr) []syntax.Node {
	var nodes []syntax.Node
	for _, x := range list {
		nodes = append(nodes, x)
	}
	return nodes
}

func (p *printer) exprs(list []syntax.Expr, depth int) {
	for i, x := range list {
		if i > 0 {
			p.write(", ")
		}
		p.expr1(x, depth)
	}
}

// list writes "open items close", on one line if it was on one line in
// the source, and otherwise one item per line with trailing commas.
func (p *printer) list(open syntax.Pos, o string, items []syntax.Expr, c string, end syntax.Pos, depth int) {
	p.write(o)
	if len(items) == 0 || !p.multiLine(open, end, exprNodes(items)...) {
		p.exprs(items, depth)
		p.write(c)
		return
	}
	p.mark(open)
	p.indent++
	for i, x := range items {
		p.linebreak(x.Pos(), i == 0)
		p.expr1(x, depth)
		p.write(",")
	}
	p.closing(end)
}

// elements writes "{elements}" of a composite literal or instance. On
// several lines, keyed values are aligned.
func (p *printer) elements(lbrace syntax.Pos, elems []*syntax.Element, end syntax.Pos) {
	p.write("{")
	var nodes []syntax.Node
	for _, e := range elems {
		nodes = append(nodes, e.Value)
	}
	if len(elems) == 0 || !p.multiLine(lbrace, end, nodes...) {
		for i, e := range elems {
			if i > 0 {
				p.write(", ")
			}
			if e.Key != nil {
				p.write(e.Key.Name + ": ")
			}
			p.expr(e.Value)
		}
		p.write("}")
		return
	}
	p.mark(lbrace)
	p.indent++
	for i, e := range elems {
		pos := e.Value.Pos()
		if e.Key != nil {
			pos = e.Key.Pos()
		}
		p.linebreak(pos, i == 0)
		if e.Key != nil {
			p.write(e.Key.Name + ":")
			p.cell()
		}
		p.expr(e.Value)
		p.write(",")
	}
	p.closing(end)
}

func (p *printer) ifExpr(x *syntax.If) {
	p.write("if ")
	if x.Name != nil {
		p.write(x.Name.Name + " := ")
	}
	p.expr(x.Cond)
	p.write(" ")
	p.block(x.Then)
	p.write(" else ")
	switch e := x.Else.(type) {
	case *syntax.ElseIf:
		p.at(e.If.Pos())
		p.ifExpr(e.If)
	case *syntax.ElseBlock:
		p.block(e.Block)
	}
}

// Blocks.

// item is an element of a block or tactic sequence.
type item struct {
	node  syntax.Node
	write func()
}

// block writes "{ items }": on one line if it was in the source, and
// otherwise one item per line, joining items that shared a source line
// with "; ".
func (p *printer) block(b *syntax.Block) {
	p.braces(b.Pos(), blockItems(p, b), b.End())
}

func blockItems(p *printer, b *syntax.Block) []item {
	var items []item
	for _, d := range b.Decls {
		items = append(items, item{d, func() { p.localDecl(d) }})
	}
	return append(items, item{b.Value, func() { p.expr(b.Value) }})
}

func (p *printer) braces(lbrace syntax.Pos, items []item, end syntax.Pos) {
	p.at(lbrace)
	p.write("{")
	var nodes []syntax.Node
	for _, it := range items {
		nodes = append(nodes, it.node)
	}
	if !p.multiLine(lbrace, end, nodes...) {
		if len(items) > 0 {
			p.write(" ")
			p.sequence(items)
			p.write(" ")
		}
		p.write("}")
		p.mark(end)
		return
	}
	p.mark(lbrace)
	p.indent++
	p.lines(items)
	p.closing(end)
}

// sequence writes items on one line.
func (p *printer) sequence(items []item) {
	for i, it := range items {
		if i > 0 {
			p.write("; ")
		}
		p.at(it.node.Pos())
		it.write()
		p.mark(it.node.End())
	}
}

// lines writes items one per line, joining those that shared a source
// line.
func (p *printer) lines(items []item) {
	for i, it := range items {
		if i > 0 && p.sameLine(items[i-1].node.End(), it.node.Pos()) && !p.commentsIn(items[i-1].node.End(), it.node.Pos()) {
			p.write("; ")
		} else {
			p.linebreak(it.node.Pos(), i == 0)
		}
		p.at(it.node.Pos())
		it.write()
		p.mark(it.node.End())
	}
}

// clauseBody writes the body of a case clause after its colon: in an
// aligned cell if it starts on the colon's line, and indented below
// otherwise.
func (p *printer) clauseBody(colon syntax.Pos, items []item) {
	p.mark(colon)
	if len(items) == 0 {
		return
	}
	p.indent++
	if p.sameLine(colon, items[0].node.Pos()) && !p.commentsIn(colon, items[0].node.Pos()) {
		p.cell()
		p.at(items[0].node.Pos())
		items[0].write()
		p.mark(items[0].node.End())
		p.lines2(items)
	} else {
		p.lines(items)
	}
	p.indent--
}

// lines2 continues lines after the first item, written in a cell.
func (p *printer) lines2(items []item) {
	for i := 1; i < len(items); i++ {
		it := items[i]
		if p.sameLine(items[i-1].node.End(), it.node.Pos()) && !p.commentsIn(items[i-1].node.End(), it.node.Pos()) {
			p.write("; ")
		} else {
			p.linebreak(it.node.Pos(), false)
		}
		p.at(it.node.Pos())
		it.write()
		p.mark(it.node.End())
	}
}

func (p *printer) localDecl(d syntax.LocalDecl) {
	switch d := d.(type) {
	case *syntax.Define:
		if d.Rest.IsValid() {
			p.write(idents(d.Names) + ", ... := ")
		} else {
			p.write(idents(d.Names) + " := ")
		}
		p.exprs(d.Values, 1)
	case *syntax.VarDef:
		p.write("var " + idents(d.Names) + " ")
		p.expr(d.Type)
		p.write(" = ")
		p.exprs(d.Values, 1)
	}
}

func (p *printer) switchExpr(x *syntax.Switch) {
	p.write("switch ")
	p.exprs(x.Scrutinees, 1)
	if len(x.Clauses) == 0 && !p.commentsIn(x.Lbrace, x.End()) {
		p.write(" {}") // no cases, on an empty type
		return
	}
	p.write(" {")
	p.mark(x.Lbrace)
	for i, c := range x.Clauses {
		p.linebreak(c.Pos(), true)
		if i == 0 {
			p.breakColumns() // the clauses align apart from the header
		}
		switch c := c.(type) {
		case *syntax.SwitchCase:
			p.write("case ")
			for i, row := range c.Alts {
				if i > 0 {
					p.write(" | ")
				}
				for j, pt := range row.Patterns {
					if j > 0 {
						p.write(", ")
					}
					p.pattern(pt)
				}
			}
			p.write(":")
			p.clauseBody(c.Colon, blockItems(p, c.Body))
		case *syntax.SwitchDefault:
			p.write("default:")
			p.clauseBody(c.Colon, blockItems(p, c.Body))
		}
	}
	p.indent++ // closing decrements
	p.closing(x.End())
}

func (p *printer) pattern(x syntax.Pattern) {
	p.at(x.Pos())
	switch x := x.(type) {
	case *syntax.WildPat:
		p.write("_")
	case *syntax.IntPat:
		p.write(x.Text)
	case *syntax.CharPat:
		p.write(x.Text)
	case *syntax.StringPat:
		p.write(x.Text)
	case *syntax.NamePat:
		p.path(x.Name)
		if x.Implicit != nil {
			p.write("[")
			for i, a := range x.Implicit {
				if i > 0 {
					p.write(", ")
				}
				if a.Key != nil {
					p.write(a.Key.Name + ": ")
				}
				p.pattern(a.Pattern)
			}
			p.write("]")
		}
		if x.Args != nil {
			p.write("(")
			p.patterns(x.Args)
			p.write(")")
		}
	case *syntax.AnonPat:
		p.write("{")
		p.patterns(x.Elems)
		p.write("}")
	case *syntax.AddPat:
		p.pattern(x.Base)
		p.write(" + " + x.Text)
	case *syntax.ParenPat:
		p.write("(")
		p.pattern(x.X)
		p.write(")")
	}
	p.mark(x.End())
}

func (p *printer) patterns(list []syntax.Pattern) {
	for i, x := range list {
		if i > 0 {
			p.write(", ")
		}
		p.pattern(x)
	}
}

func (p *printer) path(x *syntax.Path) {
	for i, id := range x.Parts {
		if i > 0 {
			p.write(".")
		}
		p.write(id.Name)
	}
}

// Tactics.

func (p *printer) tacticBlock(b *syntax.TacticBlock) {
	p.braces(b.Pos(), tacticItems(p, b.Tactics), b.End())
}

func tacticItems(p *printer, ts []syntax.Tactic) []item {
	var items []item
	for _, t := range ts {
		items = append(items, item{t, func() { p.tactic(t) }})
	}
	return items
}

func (p *printer) tactic(t syntax.Tactic) {
	switch t := t.(type) {
	case *syntax.Local:
		p.localDecl(t.Decl)
	case *syntax.Intro:
		p.write("intro")
		if t.Patterns != nil {
			p.write(" ")
			p.patterns(t.Patterns)
		}
	case *syntax.Exact:
		p.write("exact ")
		p.expr(t.E)
	case *syntax.Apply:
		p.write("apply ")
		p.expr(t.E)
	case *syntax.Show:
		p.write("show ")
		p.expr(t.E)
	case *syntax.Rfl:
		p.write("rfl")
	case *syntax.Constructor:
		p.write("constructor")
	case *syntax.Left:
		p.write("left")
	case *syntax.Right:
		p.write("right")
	case *syntax.Assumption:
		p.write("assumption")
	case *syntax.Contradiction:
		p.write("contradiction")
	case *syntax.Exfalso:
		p.write("exfalso")
	case *syntax.Decide:
		p.write("decide")
	case *syntax.Omega:
		p.write("omega")
	case *syntax.Ring:
		p.write("ring")
	case *syntax.Linarith:
		p.write("linarith")
		if t.Facts != nil {
			p.write(" ")
			p.exprs(t.Facts, 1)
		}
	case *syntax.Auto:
		p.searchTactic("auto", t.Options, t.Lemmas)
	case *syntax.Saturate:
		p.searchTactic("saturate", t.Options, t.Lemmas)
	case *syntax.SorryTactic:
		p.write("sorry")
	case *syntax.Rewrite:
		p.write("rewrite ")
		for i, r := range t.Rules {
			if i > 0 {
				p.write(", ")
			}
			if r.Reverse {
				p.write("<-")
			}
			p.expr(r.Rule)
		}
		p.location(t.At)
	case *syntax.ExistsTactic:
		p.write("exists ")
		p.exprs(t.Witnesses, 1)
	case *syntax.Unfold:
		p.write("unfold ")
		for i, n := range t.Names {
			if i > 0 {
				p.write(", ")
			}
			p.path(n)
		}
		p.location(t.At)
	case *syntax.Revert:
		p.write("revert " + idents(t.Names))
	case *syntax.Clear:
		p.write("clear " + idents(t.Names))
	case *syntax.Rename:
		p.write("rename " + t.Old.Name + " as " + t.New.Name)
	case *syntax.Specialize:
		p.write("specialize ")
		p.expr(t.App)
	case *syntax.Generalize:
		p.write("generalize ")
		p.expr(t.E)
		p.write(" == " + t.Var.Name)
		if t.Hyp != nil {
			p.write(" as " + t.Hyp.Name)
		}
	case *syntax.Subst:
		p.write("subst " + t.Name.Name)
	case *syntax.Injection:
		p.write("injection " + t.Hyp.Name)
		if t.Names != nil {
			p.write(" as " + idents(t.Names))
		}
	case *syntax.Funext:
		p.write("funext")
		if t.Names != nil {
			p.write(" " + idents(t.Names))
		}
	case *syntax.Trace:
		p.write("trace")
	case *syntax.Simp:
		p.write("simp")
		if t.Suggest {
			p.write("?")
		}
		if t.Only {
			p.write(" only")
		}
		if t.Star.IsValid() {
			p.write(" *")
			if t.Lemmas != nil {
				p.write(",")
			}
		}
		if t.Lemmas != nil {
			p.write(" ")
			p.exprs(t.Lemmas, 1)
		}
		p.location(t.At)
	case *syntax.Cases:
		p.write("cases ")
		p.expr(t.E)
		p.caseBlock(t.Block)
	case *syntax.Induction:
		p.write("induction " + t.Var.Name)
		if t.Using != nil {
			p.write(" using ")
			p.expr(t.Using)
		}
		if t.Generalizing != nil {
			p.write(" generalizing " + idents(t.Generalizing))
		}
		p.caseBlock(t.Block)
	case *syntax.Calc:
		p.write("calc {")
		p.indent++
		for i, s := range t.Steps {
			p.linebreak(s.Pos(), i == 0)
			p.expr(s.Relation)
			p.cell()
			p.write(": ")
			p.expr(s.Proof)
			p.mark(s.End())
		}
		p.closing(t.End())
	case *syntax.Focus:
		p.tacticBlock(t.Block)
	case *syntax.Try:
		p.write("try ")
		p.tacticBlock(t.Block)
		if t.OrElse != nil {
			p.write(" else ")
			p.at(t.OrElse.Pos())
			p.tactic(t.OrElse)
		}
	case *syntax.For:
		p.write("for ")
		p.tacticBlock(t.Block)
	case *syntax.IfTactic:
		p.write("if ")
		if t.Name != nil {
			p.write(t.Name.Name + " := ")
		}
		p.expr(t.Cond)
		p.write(" ")
		p.tacticBlock(t.Then)
		p.write(" else ")
		p.at(t.Else.Pos())
		p.tactic(t.Else)
	case *syntax.All:
		p.write("all ")
		p.tacticBlock(t.Block)
	}
}

func (p *printer) location(at *syntax.Location) {
	switch {
	case at == nil:
		return
	case at.All:
		p.write(" at *")
		return
	}
	p.write(" at ")
	for i, it := range at.Items {
		if i > 0 {
			p.write(", ")
		}
		if it.Name == nil {
			p.write("|-")
		} else {
			p.write(it.Name.Name)
		}
	}
}

func (p *printer) caseBlock(b *syntax.CaseBlock) {
	if b == nil {
		return
	}
	if len(b.Cases) == 0 && !p.commentsIn(b.Pos(), b.End()) {
		p.write(" {}")
		return
	}
	p.write(" {")
	p.mark(b.Pos())
	for i, c := range b.Cases {
		p.linebreak(c.Pos(), true)
		if i == 0 {
			p.breakColumns()
		}
		switch c := c.(type) {
		case *syntax.CtorCase:
			p.write("case " + c.Ctor.Name)
			if c.Names != nil {
				p.write("(" + idents(c.Names) + ")")
			}
			p.write(":")
			p.clauseBody(c.Colon, tacticItems(p, c.Body))
		case *syntax.DefaultCase:
			p.write("default:")
			p.clauseBody(c.Colon, tacticItems(p, c.Body))
		}
	}
	p.indent++ // closing decrements
	p.closing(b.End())
}

// searchTactic prints auto or saturate, with its options and lemmas.
func (p *printer) searchTactic(name string, opts []*syntax.AutoOption, lemmas []syntax.Expr) {
	p.write(name)
	if opts != nil {
		p.write("(")
		for i, o := range opts {
			if i > 0 {
				p.write(", ")
			}
			p.write(o.Key.Name + ": ")
			p.expr(o.Value)
		}
		p.write(")")
	}
	if lemmas != nil {
		p.write(" ")
		p.exprs(lemmas, 1)
	}
}
