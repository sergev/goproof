package syntax

// Temporary: replaced in T9 and T11.

func (p *parser) block() *Block {
	pos := p.pos
	var x Expr
	p.nested(func() {
		p.expect(LBRACE)
		x = p.expr()
		p.got(SEMI)
		p.expect(RBRACE)
	})
	return &Block{Span: p.span(pos), Value: x}
}

func (p *parser) ifExpr() Expr              { p.unexpected("expression"); return nil }
func (p *parser) switchExpr() Expr          { p.unexpected("expression"); return nil }
func (p *parser) tacticBlock() *TacticBlock { p.unexpected("tactic block"); return nil }
