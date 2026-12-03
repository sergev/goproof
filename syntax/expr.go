package syntax

// Expressions (spec §5).

// expr parses an expression: binary operators, and function types and
// quantifiers, whose bodies extend as far right as possible (§5.7).
func (p *parser) expr() Expr {
	return p.binaryExpr(LowestPrec)
}

// headerExpr parses an expression in a header context (§5.12).
func (p *parser) headerExpr() (x Expr) {
	p.header(func() { x = p.expr() })
	return x
}

// exprList parses "e, e, …".
func (p *parser) exprList() []Expr {
	list := []Expr{p.expr()}
	for p.got(COMMA) {
		list = append(list, p.expr())
	}
	return list
}

// binaryExpr parses binary operators of precedence prec1 or higher.
func (p *parser) binaryExpr(prec1 int) Expr {
	x := p.unaryExpr()
	for {
		op, oprec := p.tok, p.tok.Precedence()
		if oprec < prec1 || op == POW {
			return x
		}
		opPos := p.pos
		p.next()
		var y Expr
		switch op {
		case LAND, LOR, ARROW: // right-associative
			y = p.binaryExpr(oprec)
		default:
			y = p.binaryExpr(oprec + 1)
		}
		x = &Binary{Span: Span{x.Pos(), y.End()}, Op: binaryOp(op), OpPos: opPos, X: x, Y: y}
		if oprec == 4 && p.tok.Precedence() == 4 {
			p.errorf(p.pos, "comparison operators do not associate: use parentheses or &&")
		}
		if op == IFF && p.tok == IFF {
			p.errorf(p.pos, "<-> does not associate: use parentheses")
		}
	}
}

func binaryOp(tok Token) BinaryOp {
	for op, t := range binaryTokens {
		if t == tok {
			return BinaryOp(op)
		}
	}
	panic("not a binary operator: " + tok.String())
}

// unaryExpr parses "op unaryExpr" or a power expression.
func (p *parser) unaryExpr() Expr {
	p.enter()
	defer p.leave()
	pos := p.pos
	var op UnaryOp
	switch p.tok {
	case SUB:
		op = Neg
	case NOT:
		op = Not
	case TILDE:
		op = Compl
	default:
		return p.powerExpr()
	}
	p.next()
	x := p.unaryExpr()
	return &Unary{Span: Span{pos, x.End()}, Op: op, X: x}
}

// powerExpr parses "primary ^ unaryExpr": right-associative, with a
// signed exponent (§5.7).
func (p *parser) powerExpr() Expr {
	x := p.primaryExpr()
	if p.tok != POW {
		return x
	}
	opPos := p.pos
	p.next()
	y := p.unaryExpr()
	return &Binary{Span: Span{x.Pos(), y.End()}, Op: Pow, OpPos: opPos, X: x, Y: y}
}

// primaryExpr parses an operand followed by selectors, bracket and
// parenthesized arguments, and composite literal values.
func (p *parser) primaryExpr() Expr {
	x := p.operand()
	for {
		switch p.tok {
		case PERIOD:
			p.next()
			sel := p.ident()
			x = &Select{Span: Span{x.Pos(), sel.End()}, X: x, Sel: sel}
		case LBRACK:
			lbrack := p.pos
			args := p.typeArgs()
			x = &Bracket{Span: p.span(x.Pos()), X: x, Lbrack: lbrack, Args: args}
		case LPAREN:
			lparen := p.pos
			var args []Expr
			p.nested(func() {
				p.next()
				for p.tok != RPAREN {
					if p.tok == ELLIPSIS {
						args = append(args, &Ellipsis{Span: Span{p.pos, p.pos + 3}})
						p.next()
						p.got(COMMA)
						break
					}
					args = append(args, p.expr())
					if !p.got(COMMA) {
						break
					}
				}
				p.expectClosing(RPAREN, "argument list")
			})
			x = &Call{Span: p.span(x.Pos()), Fun: x, Lparen: lparen, Args: args}
		case LBRACE:
			if !isTypeName(x) || p.exprLev < 0 && (p.lits == noLits || !p.isLit()) {
				return x
			}
			x = p.compositeLit(x)
		default:
			return x
		}
	}
}

// isTypeName reports whether x may be the type of a composite literal.
func isTypeName(x Expr) bool {
	switch x := x.(type) {
	case *Name:
		return x.Name != "_"
	case *Select:
		return isTypeName(x.X)
	case *Bracket:
		return isTypeName(x.X)
	}
	return false
}

// typeArgs parses "[args]", all positional or all keyed (§5.6).
func (p *parser) typeArgs() (args []*TypeArg) {
	p.nested(func() {
		p.expect(LBRACK)
		keyed := 0
		for p.tok != RBRACK {
			pos := p.pos
			a := &TypeArg{Value: p.expr()}
			if n, ok := a.Value.(*Name); ok && p.tok == COLON {
				p.next()
				a.Key = &Ident{n.Pos(), n.Name}
				a.Value = p.expr()
				keyed++
			}
			args = append(args, a)
			if keyed > 0 && keyed < len(args) {
				p.errorf(pos, "mixed positional and keyed bracket arguments")
			}
			if !p.got(COMMA) {
				break
			}
		}
		if len(args) == 0 {
			p.errorf(p.pos, "empty bracket arguments")
		}
		p.expectClosing(RBRACK, "bracket arguments")
	})
	return args
}

// compositeLit parses "{elements}" after the type, which may be nil.
func (p *parser) compositeLit(typ Expr) Expr {
	from := p.pos
	if typ != nil {
		from = typ.Pos()
	}
	lit := &CompositeLit{Type: typ, Lbrace: p.pos}
	lit.Elems = p.elements()
	lit.Span = p.span(from)
	return lit
}

// elements parses "{ [key:] value, … }" (§5.9).
func (p *parser) elements() (elems []*Element) {
	p.nested(func() {
		p.expect(LBRACE)
		for p.tok != RBRACE {
			e := &Element{Value: p.expr()}
			if n, ok := e.Value.(*Name); ok && p.tok == COLON {
				p.next()
				e.Key = &Ident{n.Pos(), n.Name}
				e.Value = p.expr()
			}
			elems = append(elems, e)
			if !p.got(COMMA) {
				break
			}
		}
		p.expectClosing(RBRACE, "composite literal")
	})
	return elems
}

// operand parses a name, literal, universe, parenthesized expression,
// anonymous constructor, function type or literal, quantifier, if, switch,
// or proof expression.
func (p *parser) operand() Expr {
	pos := p.pos
	switch p.tok {
	case IDENT:
		name := p.lit
		p.next()
		if name == "_" {
			return &Hole{p.span(pos)}
		}
		return &Name{p.span(pos), name}
	case INT:
		x := &IntLit{Text: p.lit, Value: IntValue(p.lit)}
		p.next()
		x.Span = p.span(pos)
		return x
	case CHAR:
		x := &CharLit{Text: p.lit, Value: CharValue(p.lit)}
		p.next()
		x.Span = p.span(pos)
		return x
	case STRING:
		x := &StringLit{Text: p.lit, Value: StringValue(p.lit)}
		p.next()
		x.Span = p.span(pos)
		return x
	case SORRY:
		p.next()
		return &Sorry{p.span(pos)}
	case PROP:
		p.next()
		return &Prop{p.span(pos)}
	case TYPEU:
		p.next()
		x := &Type{}
		if p.tok == LPAREN {
			x.Level = p.parenLevel()
		}
		x.Span = p.span(pos)
		return x
	case LEVEL:
		p.errorf(pos, "Level may only be the type of a bracket parameter")
	case SORT:
		p.next()
		if p.tok != LPAREN {
			p.unexpected("( after Sort")
		}
		x := &Sort{Level: p.parenLevel()}
		x.Span = p.span(pos)
		return x
	case LPAREN:
		var x Expr
		p.nested(func() {
			p.next()
			x = p.expr()
			p.expectClosing(RPAREN, "parenthesized expression")
		})
		return &Paren{p.span(pos), x}
	case LBRACE:
		if p.exprLev < 0 && p.lits == noLits { // a header is not empty
			p.unexpected("expression")
		}
		return p.compositeLit(nil)
	case FUNC:
		return p.funcTypeOrLit()
	case FORALL:
		p.next()
		sig := p.signature()
		sig.Explicit = asNames(sig.Explicit)
		body := p.expr()
		return &Forall{Span: Span{pos, body.End()}, Sig: sig, Body: body}
	case EXISTS:
		p.next()
		if p.tok != LPAREN {
			p.unexpected("( after exists")
		}
		params, rparen := p.params(RPAREN, false)
		params = asNames(params)
		body := p.expr()
		return &Exists{Span: Span{pos, body.End()}, Params: params, Rparen: rparen, Body: body}
	case IF:
		return p.ifExpr()
	case SWITCH:
		return p.switchExpr()
	case PROOF:
		p.next()
		block := p.tacticBlock()
		return &ProofExpr{p.span(pos), block}
	}
	p.unexpected("expression")
	return nil
}

// funcTypeOrLit parses "func signature result" (a function type), or
// "func signature [result] block" (a function literal) outside header
// contexts (§5.3, §5.5).
func (p *parser) funcTypeOrLit() Expr {
	pos := p.expect(FUNC)
	sig := p.signature()
	if p.tok == LBRACE && p.exprLev >= 0 {
		sig.Explicit = asNames(sig.Explicit)
		body := p.block()
		return &FuncLit{Span: p.span(pos), Sig: sig, Body: body}
	}
	if p.exprLev < 0 {
		result := p.expr() // a function type in a header
		return &FuncType{Span: Span{pos, result.End()}, Sig: sig, Result: result}
	}
	// The result of a literal is a header context. If no block follows,
	// this is a function type: the header made no difference, since only
	// a '{' would have continued the result.
	var result Expr
	p.header(func() { result = p.expr() })
	if p.tok == LBRACE {
		sig.Explicit = asNames(sig.Explicit)
		body := p.block()
		return &FuncLit{Span: p.span(pos), Sig: sig, Result: result, Body: body}
	}
	return &FuncType{Span: Span{pos, result.End()}, Sig: sig, Result: result}
}

// signature parses "[implicit](explicit)" (§5.3). The bracket list is
// optional; the parenthesized one is required.
func (p *parser) signature() *Signature {
	sig := &Signature{}
	if p.tok == LBRACK {
		sig.Implicit, sig.Rbrack = p.params(RBRACK, true)
	}
	if p.tok != LPAREN {
		p.unexpected("(")
	}
	sig.Explicit, sig.Rparen = p.params(RPAREN, false)
	return sig
}

// params parses a parameter list in brackets or parentheses, ending with
// closing, and the position of closing (§5.3). Within one list, either every parameter is named or none
// is. Bracket parameters must be named.
func (p *parser) params(closing Token, named bool) (_ []*ParamDecl, end Pos) {
	type item struct {
		name  *Ident
		typ   Expr
		level bool // the type is Level
	}
	var items []item
	pos := p.pos
	// paramType parses a parameter's type, which in brackets may be Level.
	paramType := func(it *item) {
		if p.tok == LEVEL && closing == RBRACK {
			p.next()
			it.level = true
			return
		}
		it.typ = p.expr()
	}
	p.nested(func() {
		p.next() // ( or [
		for p.tok != closing {
			x := p.expr()
			it := item{typ: x}
			if id := asIdent(x); id != nil && p.tok != COMMA && p.tok != closing {
				it = item{name: id}
				paramType(&it)
			}
			items = append(items, it)
			if !p.got(COMMA) {
				break
			}
		}
		if closing == RBRACK && len(items) == 0 {
			p.errorf(p.pos, "empty bracket parameters")
		}
		end = p.expectClosing(closing, "parameter list")
	})

	// Named: "a, b Nat" groups bare names with the next type.
	anyNamed := false
	for _, it := range items {
		anyNamed = anyNamed || it.name != nil
	}
	if !anyNamed {
		if named && len(items) > 0 {
			p.errorf(pos, "bracket parameters must be named")
		}
		var list []*ParamDecl
		for _, it := range items {
			list = append(list, &ParamDecl{Type: it.typ})
		}
		return list, end
	}
	var list []*ParamDecl
	var names []*Ident
	for _, it := range items {
		if it.name == nil {
			id := asIdent(it.typ)
			if id == nil {
				p.errorf(it.typ.Pos(), "mixed named and unnamed parameters")
			}
			names = append(names, id)
			continue
		}
		list = append(list, &ParamDecl{Names: append(names, it.name), Type: it.typ, Level: it.level})
		names = nil
	}
	if len(names) > 0 {
		p.errorf(names[0].Pos(), "mixed named and unnamed parameters")
	}
	for i, d := range list {
		if d.Level && i > 0 && !list[i-1].Level {
			p.errorf(d.Names[0].Pos(), "level parameters must come first in brackets")
		}
	}
	return list, end
}

func asIdent(x Expr) *Ident {
	switch x := x.(type) {
	case *Name:
		return &Ident{x.Pos(), x.Name}
	case *Hole:
		return &Ident{x.Pos(), "_"}
	}
	return nil
}

// asNames turns unnamed parameters that are bare identifiers into names
// without types, as in quantifiers and function literals (§5.4, §5.5).
func asNames(list []*ParamDecl) []*ParamDecl {
	for _, d := range list {
		if d.Names == nil {
			if id := asIdent(d.Type); id != nil {
				d.Names, d.Type = []*Ident{id}, nil
			}
		}
	}
	return list
}

// Levels (§5.2)

// parenLevel parses "(level)" after Type or Sort.
func (p *parser) parenLevel() (l Level) {
	p.nested(func() {
		p.expect(LPAREN)
		l = p.level()
		p.expectClosing(RPAREN, "universe level")
	})
	return l
}

// level parses a universe level.
func (p *parser) level() Level {
	p.enter()
	defer p.leave()
	pos := p.pos
	var l Level
	switch p.tok {
	case INT:
		n, ok := parseInt(p.lit)
		if !ok {
			p.errorf(pos, "universe level %s too large", p.lit)
		}
		text := p.lit
		p.next()
		l = &LevelNum{p.span(pos), text, n}
	case IDENT:
		name := p.lit
		p.next()
		if (name == "max" || name == "imax") && p.tok == LPAREN {
			var x, y Level
			p.nested(func() {
				p.next()
				x = p.level()
				p.expect(COMMA)
				y = p.level()
				p.expectClosing(RPAREN, "universe level")
			})
			if name == "max" {
				l = &LevelMax{p.span(pos), x, y}
			} else {
				l = &LevelIMax{p.span(pos), x, y}
			}
		} else {
			l = &LevelParam{p.span(pos), name}
		}
	case LPAREN:
		var x Level
		p.nested(func() {
			p.next()
			x = p.level()
			p.expectClosing(RPAREN, "universe level")
		})
		l = &LevelParen{p.span(pos), x}
	default:
		p.unexpected("universe level")
	}
	for p.tok == ADD {
		p.next()
		if p.tok != INT {
			p.unexpected("integer after + in universe level")
		}
		n, ok := parseInt(p.lit)
		if !ok {
			p.errorf(p.pos, "universe level %s too large", p.lit)
		}
		text := p.lit
		p.next()
		l = &LevelAdd{p.span(pos), l, text, n}
	}
	return l
}
