package syntax

// Temporary: replaced in T11. Skips a tactic block.
func (p *parser) tacticBlock() *TacticBlock {
	pos := p.pos
	p.nested(func() {
		p.expect(LBRACE)
		for depth := 1; depth > 0; p.next() {
			switch p.tok {
			case LBRACE:
				depth++
			case RBRACE:
				depth--
			case EOF:
				p.unexpected("}")
			}
		}
	})
	return &TacticBlock{Span: p.span(pos)}
}
