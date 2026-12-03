package syntax

// Blocks, if, and switch (spec §5.10, §5.11).

// block parses "{ local definitions; value }".
func (p *parser) block() (b *Block) {
	pos := p.pos
	p.nested(func() {
		p.expect(LBRACE)
		b = p.blockBody(pos, RBRACE)
		p.expect(RBRACE)
	})
	b.Span = p.span(pos)
	return b
}

// blockBody parses local definitions and a value, up to a token in stop,
// which is not consumed.
func (p *parser) blockBody(pos Pos, stop ...Token) *Block {
	b := &Block{}
	for {
		if p.atAny(stop) {
			p.errorf(p.pos, "missing value at end of block")
		}
		d, x := p.localDeclOrExpr()
		if d == nil {
			b.Value = x
			if !p.atAny(stop) && p.tok == SEMI {
				p.next()
			}
			if !p.atAny(stop) {
				p.unexpected("end of block after its value")
			}
			b.Span = Span{pos, x.End()}
			return b
		}
		b.Decls = append(b.Decls, d)
		if !p.atAny(stop) {
			if p.tok != SEMI {
				p.unexpected("newline or ; after local definition")
			}
			p.next()
		}
	}
}

func (p *parser) atAny(toks []Token) bool {
	for _, t := range toks {
		if p.tok == t {
			return true
		}
	}
	return false
}

// localDeclOrExpr parses a local definition, "a, b := e1, e2" or
// "var x T = e", or else an expression.
func (p *parser) localDeclOrExpr() (LocalDecl, Expr) {
	pos := p.pos
	if p.tok == VAR {
		p.next()
		names := p.identList()
		typ := p.expr()
		p.expect(ASSIGN)
		values := p.exprList()
		return &VarDef{Span: p.span(pos), Names: names, Type: typ, Values: values}, nil
	}
	p.rejectGoKeyword()
	x := p.expr()
	if p.tok != DEFINE && p.tok != COMMA {
		return nil, x
	}
	id := asIdent(x)
	if id == nil {
		p.unexpected("end of block after its value")
	}
	names := []*Ident{id}
	rest := NoPos
	for p.got(COMMA) {
		if p.tok == ELLIPSIS {
			rest = p.pos
			p.next()
			break
		}
		names = append(names, p.ident())
	}
	p.expect(DEFINE)
	values := p.exprList()
	return &Define{Span: p.span(pos), Names: names, Rest: rest, Values: values}, nil
}

// rejectGoKeyword reports Go statements, which Goproof does not have.
func (p *parser) rejectGoKeyword() {
	switch p.tok {
	case BREAK, CHAN, CONST, CONTINUE, DEFER, FALLTHROUGH, FOR, GO, GOTO, MAP, RANGE, RETURN, SELECT:
		p.errorf(p.pos, "unexpected %s: Goproof has no %s", p.tok, p.tok)
	}
}

// ifExpr parses "if [name :=] cond block else (if … | block)".
func (p *parser) ifExpr() Expr {
	pos := p.expect(IF)
	x := &If{}
	p.litHeader(ifLits, func() {
		cond := p.expr()
		if p.tok == DEFINE {
			if x.Name = asIdent(cond); x.Name == nil {
				p.unexpected("{")
			}
			p.next()
			cond = p.expr()
		}
		x.Cond = cond
	})
	x.Then = p.block()
	if p.tok != ELSE {
		p.errorf(p.pos, "missing else: if is an expression, so it needs both branches")
	}
	x.ElsePos = p.pos
	p.next()
	if p.tok == IF {
		x.Else = &ElseIf{p.ifExpr().(*If)}
	} else {
		x.Else = &ElseBlock{p.block()}
	}
	x.Span = p.span(pos)
	return x
}

// switchExpr parses "switch scrutinees { clauses }".
func (p *parser) switchExpr() Expr {
	pos := p.expect(SWITCH)
	x := &Switch{}
	p.litHeader(switchLits, func() { x.Scrutinees = p.exprList() })
	x.Lbrace = p.pos
	p.nested(func() {
		p.expect(LBRACE)
		for p.tok == CASE || p.tok == DEFAULT {
			x.Clauses = append(x.Clauses, p.switchClause())
		}
		p.rejectGoKeyword()
		p.expect(RBRACE)
	})
	x.Span = p.span(pos)
	return x
}

// switchClause parses "case alts: body" or "default: body".
func (p *parser) switchClause() SwitchClause {
	pos := p.pos
	var alts []*PatternRow
	if p.got(CASE) {
		alts = append(alts, p.patternRow())
		for p.got(OR) {
			alts = append(alts, p.patternRow())
		}
	} else {
		p.expect(DEFAULT)
	}
	colon := p.expect(COLON)
	body := p.blockBody(p.pos, CASE, DEFAULT, RBRACE)
	if alts == nil {
		return &SwitchDefault{Span: p.span(pos), Colon: colon, Body: body}
	}
	return &SwitchCase{Span: p.span(pos), Alts: alts, Colon: colon, Body: body}
}

// patternRow parses "p, q, …": one pattern per scrutinee.
func (p *parser) patternRow() *PatternRow {
	row := &PatternRow{Patterns: []Pattern{p.pattern()}}
	for p.got(COMMA) {
		row.Patterns = append(row.Patterns, p.pattern())
	}
	return row
}

// pattern parses "simple [+ n]".
func (p *parser) pattern() Pattern {
	x := p.simplePattern()
	if p.tok != ADD {
		return x
	}
	p.next()
	if p.tok != INT {
		p.unexpected("integer after + in pattern")
	}
	text := p.lit
	p.next()
	return &AddPat{Span: p.span(x.Pos()), Base: x, Text: text, Offset: IntValue(text)}
}

func (p *parser) simplePattern() Pattern {
	p.enter()
	defer p.leave()
	pos := p.pos
	switch p.tok {
	case IDENT:
		if p.lit == "_" {
			p.next()
			return &WildPat{p.span(pos)}
		}
		x := &NamePat{Name: p.path()}
		if p.tok == LBRACK {
			x.Implicit = p.patternArgs()
		}
		if p.tok == LPAREN {
			x.Args = p.patternList(LPAREN, RPAREN)
		}
		x.Span = p.span(pos)
		return x
	case INT:
		x := &IntPat{Text: p.lit, Value: IntValue(p.lit)}
		p.next()
		x.Span = p.span(pos)
		return x
	case CHAR:
		x := &CharPat{Text: p.lit, Value: CharValue(p.lit)}
		p.next()
		x.Span = p.span(pos)
		return x
	case STRING:
		x := &StringPat{Text: p.lit, Value: StringValue(p.lit)}
		p.next()
		x.Span = p.span(pos)
		return x
	case LBRACE:
		elems := p.patternList(LBRACE, RBRACE)
		return &AnonPat{p.span(pos), elems}
	case LPAREN:
		var x Pattern
		p.nested(func() {
			p.next()
			x = p.pattern()
			p.expectClosing(RPAREN, "pattern")
		})
		return &ParenPat{p.span(pos), x}
	}
	p.unexpected("pattern")
	return nil
}

// path parses "a.b.c".
func (p *parser) path() *Path {
	path := &Path{Parts: []*Ident{p.ident()}}
	for p.got(PERIOD) {
		path.Parts = append(path.Parts, p.ident())
	}
	return path
}

// patternList parses "open [p, q, …[,]] close".
func (p *parser) patternList(open, close Token) (list []Pattern) {
	p.nested(func() {
		p.expect(open)
		for p.tok != close {
			list = append(list, p.pattern())
			if !p.got(COMMA) {
				break
			}
		}
		p.expectClosing(close, "pattern")
	})
	return list
}

// patternArgs parses "[k]" or "[n: k]" in a pattern.
func (p *parser) patternArgs() (args []*PatternArg) {
	p.nested(func() {
		p.expect(LBRACK)
		for p.tok != RBRACK {
			a := &PatternArg{Pattern: p.pattern()}
			if n, ok := a.Pattern.(*NamePat); ok && p.tok == COLON && len(n.Name.Parts) == 1 && n.Implicit == nil && n.Args == nil {
				p.next()
				a.Key = n.Name.Parts[0]
				a.Pattern = p.pattern()
			}
			args = append(args, a)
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
