package syntax

// Tactics (spec §7).

import "slices"

// tacticBlock parses "{ tactics }".
func (p *parser) tacticBlock() *TacticBlock {
	pos := p.pos
	b := &TacticBlock{}
	p.nested(func() {
		p.expect(LBRACE)
		b.Tactics = p.tacticSeq(RBRACE)
		p.expect(RBRACE)
	})
	b.Span = p.span(pos)
	return b
}

// tacticSeq parses tactics separated by semicolons, up to a token in stop,
// which is not consumed.
func (p *parser) tacticSeq(stop ...Token) []Tactic {
	var list []Tactic
	for !p.atAny(stop) {
		list = append(list, p.tactic())
		if p.atAny(stop) {
			break
		}
		if p.tok != SEMI {
			p.unexpected("newline or ; after tactic")
		}
		p.next()
	}
	return list
}

// TacticNames are the names of the tactics that are identifiers, not
// keywords (§7), sorted: tactic parses them.
var TacticNames = []string{
	"all", "apply", "assumption", "auto", "calc", "cases", "clear", "constructor",
	"contradiction", "decide", "exact", "exfalso", "funext", "generalize",
	"induction", "injection", "intro", "left", "linarith", "omega", "rename",
	"revert", "rewrite", "rfl", "right", "ring", "saturate", "show", "simp", "simp?",
	"specialize", "subst", "trace", "try", "unfold",
}

// tactic parses one tactic. Tactic names are identifiers, recognized only
// here; "names := e" is always a local definition (§7.2).
func (p *parser) tactic() Tactic {
	p.enter()
	defer p.leave()
	pos := p.pos
	switch p.tok {
	case VAR:
		d, _ := p.localDeclOrExpr()
		return &Local{p.span(pos), d}
	case IDENT:
		if next := p.peek(); next == DEFINE || next == COMMA {
			if d, _ := p.localDeclOrExpr(); d != nil {
				return &Local{p.span(pos), d}
			}
			p.unexpected(":=")
		}
	case LBRACE:
		b := p.tacticBlock()
		return &Focus{b.Span, b}
	case EXISTS:
		p.next()
		return &ExistsTactic{Witnesses: p.exprList(), Span: p.span(pos)}
	case FOR:
		p.next()
		return &For{Block: p.tacticBlock(), Span: p.span(pos)}
	case IF:
		return p.ifTactic()
	case SORRY:
		p.next()
		return &SorryTactic{p.span(pos)}
	default:
		p.unexpected("tactic")
	}

	name := p.lit
	p.next()
	switch name {
	case "intro":
		t := &Intro{}
		if !p.atTacticEnd() {
			t.Patterns = []Pattern{p.pattern()}
			for p.got(COMMA) {
				t.Patterns = append(t.Patterns, p.pattern())
			}
		}
		t.Span = p.span(pos)
		return t
	case "exact":
		return &Exact{E: p.expr(), Span: p.span(pos)}
	case "apply":
		return &Apply{E: p.expr(), Span: p.span(pos)}
	case "show":
		return &Show{E: p.expr(), Span: p.span(pos)}
	case "rfl":
		return &Rfl{p.span(pos)}
	case "constructor":
		return &Constructor{p.span(pos)}
	case "left":
		return &Left{p.span(pos)}
	case "right":
		return &Right{p.span(pos)}
	case "assumption":
		return &Assumption{p.span(pos)}
	case "contradiction":
		return &Contradiction{p.span(pos)}
	case "exfalso":
		return &Exfalso{p.span(pos)}
	case "decide":
		return &Decide{p.span(pos)}
	case "omega":
		return &Omega{p.span(pos)}
	case "ring":
		return &Ring{p.span(pos)}
	case "linarith":
		t := &Linarith{}
		if !p.atTacticEnd() {
			t.Facts = p.exprList()
		}
		t.Span = p.span(pos)
		return t
	case "saturate":
		t := &Saturate{}
		if p.tok == LPAREN && p.peek2(IDENT, COLON) {
			t.Options = p.autoOptions("saturate")
		}
		if !p.atTacticEnd() {
			t.Lemmas = p.exprList()
		}
		t.Span = p.span(pos)
		return t
	case "auto":
		t := &Auto{}
		if p.tok == LPAREN && p.peek2(IDENT, COLON) {
			t.Options = p.autoOptions("auto")
		}
		if !p.atTacticEnd() {
			t.Lemmas = p.exprList()
		}
		t.Span = p.span(pos)
		return t
	case "rewrite":
		t := &Rewrite{Rules: []*RewriteRule{p.rewriteRule()}}
		for p.got(COMMA) {
			t.Rules = append(t.Rules, p.rewriteRule())
		}
		t.At = p.location()
		t.Span = p.span(pos)
		return t
	case "unfold":
		t := &Unfold{Names: []*Path{p.path()}}
		for p.got(COMMA) {
			t.Names = append(t.Names, p.path())
		}
		t.At = p.location()
		t.Span = p.span(pos)
		return t
	case "revert":
		return &Revert{Names: p.identList(), Span: p.span(pos)}
	case "clear":
		return &Clear{Names: p.identList(), Span: p.span(pos)}
	case "rename":
		t := &Rename{Old: p.ident()}
		p.expectWord("as")
		t.New = p.ident()
		t.Span = p.span(pos)
		return t
	case "specialize":
		return &Specialize{App: p.expr(), Span: p.span(pos)}
	case "generalize":
		// e == x is parsed as one equation, then split.
		e := p.expr()
		b, ok := e.(*Binary)
		x, isName := (*Name)(nil), false
		if ok && b.Op == Eq {
			x, isName = b.Y.(*Name)
		}
		if !isName {
			p.errorf(e.Pos(), "generalize needs e == x, with a new name x")
		}
		t := &Generalize{E: b.X, Var: &Ident{x.Pos(), x.Name}}
		if p.word("as") {
			p.next()
			t.Hyp = p.ident()
		}
		t.Span = p.span(pos)
		return t
	case "subst":
		return &Subst{Name: p.ident(), Span: p.span(pos)}
	case "injection":
		t := &Injection{Hyp: p.ident()}
		if p.word("as") {
			p.next()
			t.Names = p.identList()
		}
		t.Span = p.span(pos)
		return t
	case "funext":
		t := &Funext{}
		if !p.atTacticEnd() {
			t.Names = p.identList()
		}
		t.Span = p.span(pos)
		return t
	case "trace":
		return &Trace{p.span(pos)}
	case "simp", "simp?":
		t := &Simp{Suggest: name == "simp?"}
		if p.word("only") {
			p.next()
			t.Only = true
		}
		if !p.atTacticEnd() && !p.word("at") {
			for {
				if p.tok == MUL {
					if t.Star.IsValid() {
						p.errorf(p.pos, "* given twice in simp")
					}
					t.Star = p.pos
					p.endsLine()
					p.next()
				} else {
					t.Lemmas = append(t.Lemmas, p.expr())
				}
				if !p.got(COMMA) {
					break
				}
			}
		}
		t.At = p.location()
		t.Span = p.span(pos)
		return t
	case "cases":
		t := &Cases{}
		p.litHeader(casesLits, func() { t.E = p.expr() })
		if p.tok == LBRACE {
			t.Block = p.caseBlock()
		}
		t.Span = p.span(pos)
		return t
	case "induction":
		t := &Induction{Var: p.ident()}
		if p.word("using") {
			p.next()
			p.litHeader(casesLits, func() { t.Using = p.expr() })
		}
		if p.word("generalizing") {
			p.next()
			t.Generalizing = p.identList()
		}
		if p.tok == LBRACE {
			t.Block = p.caseBlock()
		}
		t.Span = p.span(pos)
		return t
	case "calc":
		return p.calc(pos)
	case "try":
		t := &Try{Block: p.tacticBlock()}
		if p.got(ELSE) {
			switch {
			case p.word("try"):
				t.OrElse = p.tactic()
			case p.tok == LBRACE:
				b := p.tacticBlock()
				t.OrElse = &Focus{b.Span, b}
			default:
				p.unexpected("{ or try after else")
			}
		}
		t.Span = p.span(pos)
		return t
	case "all":
		return &All{Block: p.tacticBlock(), Span: p.span(pos)}
	}
	p.errorf(pos, "unknown tactic %s", name)
	return nil
}

// ifTactic parses "if [name :=] cond { tactics } else (if … | { tactics })".
func (p *parser) ifTactic() *IfTactic {
	pos := p.expect(IF)
	t := &IfTactic{}
	p.litHeader(ifLits, func() {
		cond := p.expr()
		if p.tok == DEFINE {
			if t.Name = asIdent(cond); t.Name == nil {
				p.unexpected("{")
			}
			p.next()
			cond = p.expr()
		}
		t.Cond = cond
	})
	t.Then = p.tacticBlock()
	if p.tok != ELSE {
		p.errorf(p.pos, "missing else: the if tactic splits the goal in two")
	}
	t.ElsePos = p.pos
	p.next()
	if p.tok == IF {
		t.Else = p.ifTactic()
	} else {
		b := p.tacticBlock()
		t.Else = &Focus{b.Span, b}
	}
	t.Span = p.span(pos)
	return t
}

// word reports whether the current token is the identifier w, a word
// recognized by position such as at or only (§7.2).
func (p *parser) word(w string) bool { return p.tok == IDENT && p.lit == w }

// atTacticEnd reports whether the current token ends a tactic.
func (p *parser) atTacticEnd() bool {
	return p.tok == SEMI || p.tok == RBRACE || p.tok == EOF || p.tok == CASE || p.tok == DEFAULT
}

// rewriteRule parses "rule" or "<-rule".
func (p *parser) rewriteRule() *RewriteRule {
	pos := p.pos
	r := &RewriteRule{Reverse: p.got(LARROW)}
	r.Rule = p.expr()
	r.Span = p.span(pos)
	return r
}

// peek2 reports whether the two tokens after the current one are a and b.
func (p *parser) peek2(a, b Token) bool {
	s := p.lookahead()
	scan := func() Token {
		for {
			if _, tok, _ := s.Scan(); tok != COMMENT {
				return tok
			}
		}
	}
	return scan() == a && scan() == b
}

// autoOptions parses "(key: value, …)" after auto or saturate (§7.8).
func (p *parser) autoOptions(tactic string) []*AutoOption {
	var opts []*AutoOption
	p.nested(func() {
		p.expect(LPAREN)
		for p.tok != RPAREN {
			pos := p.pos
			o := &AutoOption{Key: p.ident()}
			if !slices.Contains(AutoOptions, o.Key.Name) {
				p.errorf(o.Key.Pos(), "unknown option %s of %s", o.Key.Name, tactic)
			}
			for _, prev := range opts {
				if prev.Key.Name == o.Key.Name {
					p.errorf(o.Key.Pos(), "option %s of %s given twice", o.Key.Name, tactic)
				}
			}
			p.expect(COLON)
			o.Value = p.expr()
			o.Span = p.span(pos)
			opts = append(opts, o)
			if !p.got(COMMA) {
				break
			}
		}
		p.expectClosing(RPAREN, "options of "+tactic)
	})
	return opts
}

// expectWord consumes the word w, recognized by position (§7.2).
func (p *parser) expectWord(w string) {
	if !p.word(w) {
		p.unexpected(w)
	}
	p.next()
}

// endsLine makes a newline after the current token end the tactic, as
// after a name: * and - do not end lines in Go.
func (p *parser) endsLine() { p.scanner.insertSemi = true }

// location parses an optional "at *" or "at h1, |-, h2" (§7.8).
func (p *parser) location() *Location {
	if !p.word("at") {
		return nil
	}
	pos := p.pos
	p.next()
	l := &Location{}
	if p.tok == MUL {
		p.endsLine()
		p.next()
		l.All = true
	} else {
		l.Items = []*LocationItem{p.locationItem()}
		for p.got(COMMA) {
			l.Items = append(l.Items, p.locationItem())
		}
	}
	l.Span = p.span(pos)
	return l
}

// locationItem parses a hypothesis, or |- for the target, written
// without a space.
func (p *parser) locationItem() *LocationItem {
	pos := p.pos
	if p.tok != OR {
		id := p.ident()
		return &LocationItem{Span{id.Pos(), id.End()}, id}
	}
	end := p.tokEnd
	p.next()
	if p.tok != SUB || p.pos != end {
		p.unexpected("|- or a hypothesis")
	}
	p.endsLine()
	p.next()
	return &LocationItem{Span: p.span(pos)}
}

// caseBlock parses "{ case …: tactics … }" (§7.5).
func (p *parser) caseBlock() *CaseBlock {
	pos := p.pos
	b := &CaseBlock{}
	p.nested(func() {
		p.expect(LBRACE)
		for p.tok == CASE || p.tok == DEFAULT {
			b.Cases = append(b.Cases, p.tacticCase())
		}
		p.expect(RBRACE)
	})
	b.Span = p.span(pos)
	return b
}

// tacticCase parses "case Ctor(names): tactics" or "default: tactics".
func (p *parser) tacticCase() TacticCase {
	pos := p.pos
	if p.got(DEFAULT) {
		colon := p.expect(COLON)
		body := p.tacticSeq(CASE, DEFAULT, RBRACE)
		return &DefaultCase{Span: p.span(pos), Colon: colon, Body: body}
	}
	p.expect(CASE)
	c := &CtorCase{Ctor: p.ident()}
	if p.tok == LPAREN {
		p.nested(func() {
			p.next()
			if p.tok != RPAREN {
				c.Names = p.identList()
			}
			p.expectClosing(RPAREN, "case names")
		})
	}
	c.Colon = p.expect(COLON)
	c.Body = p.tacticSeq(CASE, DEFAULT, RBRACE)
	c.Span = p.span(pos)
	return c
}

// calc parses "calc { relation : proof; … }" (§7.6).
func (p *parser) calc(pos Pos) *Calc {
	t := &Calc{}
	p.nested(func() {
		p.expect(LBRACE)
		for p.tok != RBRACE {
			spos := p.pos
			s := &CalcStep{Relation: p.expr()}
			s.Colon = p.expect(COLON)
			s.Proof = p.expr()
			s.Span = p.span(spos)
			t.Steps = append(t.Steps, s)
			if p.tok != RBRACE {
				if p.tok != SEMI {
					p.unexpected("newline or ; after calc step")
				}
				p.next()
			}
		}
		p.next()
	})
	t.Span = p.span(pos)
	return t
}
