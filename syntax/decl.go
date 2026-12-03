package syntax

// Source files and declarations (spec §6).

// ParseFile parses a source file. It returns the AST, which is never nil,
// and the errors and warnings. A declaration with a syntax error is a
// BadDecl.
func ParseFile(fset *FileSet, filename string, src []byte) (*SourceFile, []*Error) {
	return parseFile(fset.AddFile(filename, src))
}

// Parse parses a file already in a file set, as ParseFile does.
func Parse(f *File) (*SourceFile, []*Error) { return parseFile(f) }

func parseFile(f *File) (sf *SourceFile, errs []*Error) {
	var p parser
	sf = &SourceFile{Filename: f.Name(), Span: Span{f.Pos(0), f.Pos(f.Size())}}
	p.protect(func() { p.init(f) }, func(Pos) {})

	// The package clause.
	p.protect(func() {
		sf.Doc = p.leadComment
		sf.Package = p.pos
		if p.tok != PACKAGE {
			p.errorf(p.pos, "unexpected %s, expected package clause", p.tokDesc())
		}
		p.next()
		sf.Name = p.ident()
		p.endDecl()
	}, func(Pos) {})

	// Imports, then declarations.
	for p.tok == IMPORT {
		p.protect(func() {
			sf.Imports = append(sf.Imports, p.importDecl())
			p.endDecl()
		}, func(Pos) {})
	}
	for p.tok != EOF {
		start := p.pos
		p.protect(func() {
			if p.tok == IMPORT {
				p.errorf(p.pos, "imports must appear before other declarations")
			}
			sf.Decls = append(sf.Decls, p.topLevelDecl())
			p.endDecl()
		}, func(from Pos) {
			sf.Decls = append(sf.Decls, &BadDecl{DeclCommon{Span: Span{start, max(p.prevEnd, start)}}})
		})
	}
	sf.Comments = p.comments
	return sf, p.errors
}

// protect runs parse. After a syntax error, it skips to the next
// top-level declaration, and calls bad with the position of the error.
func (p *parser) protect(parse func(), bad func(Pos)) {
	start := p.pos
	defer func() {
		r := recover()
		if r == nil {
			p.declError = false
			return
		}
		if _, ok := r.(bailout); !ok {
			panic(r)
		}
		errPos := p.pos
		p.exprLev, p.depth = 0, 0 // a panic skipped the restores
		p.sync(start)
		bad(errPos)
		p.declError = false
	}()
	parse()
}

// sync skips to a token that starts a top-level declaration at the start of
// a line, other than the one at start (Appendix B).
func (p *parser) sync(start Pos) {
	p.syncing = true
	defer func() { p.syncing = false }()
	for p.tok != EOF {
		if p.pos != start && p.startsDecl() {
			return
		}
		p.next()
	}
}

// startsDecl reports whether the current token can start a top-level
// declaration, and is the first on its line.
func (p *parser) startsDecl() bool {
	switch p.tok {
	case FUNC, THEOREM, AXIOM, TYPE, VAR, INSTANCE, IMPORT, DIRECTIVE, ATTRIBUTE:
		return p.file.Position(p.pos).Column == 1
	}
	return false
}

// endDecl expects the semicolon after a top-level declaration.
func (p *parser) endDecl() {
	if p.tok != EOF && !p.got(SEMI) {
		p.unexpected("newline or ; after top-level declaration")
	}
}

// importDecl parses "import spec" or "import ( specs )".
func (p *parser) importDecl() *ImportDecl {
	pos := p.expect(IMPORT)
	d := &ImportDecl{}
	if p.got(LPAREN) {
		d.Grouped = true
		for p.tok != RPAREN {
			d.Specs = append(d.Specs, p.importSpec())
			if p.tok != RPAREN {
				p.expect(SEMI)
			}
		}
		p.next()
	} else {
		d.Specs = []*ImportSpec{p.importSpec()}
	}
	d.Span = p.span(pos)
	return d
}

// importSpec parses "[name | .] path".
func (p *parser) importSpec() *ImportSpec {
	s := &ImportSpec{Doc: p.leadComment}
	pos := p.pos
	switch p.tok {
	case IDENT:
		id := p.ident()
		s.Name = &NamedImport{Span{id.Pos(), id.End()}, id}
	case PERIOD:
		s.Name = &DotImport{Span{p.pos, p.tokEnd}}
		p.next()
	}
	if p.tok != STRING {
		p.unexpected("import path")
	}
	s.PathPos, s.PathText, s.Path = p.pos, p.lit, StringValue(p.lit)
	if s.Path == "" {
		p.errorf(p.pos, "invalid import path: empty")
	}
	p.next()
	s.Span = p.span(pos)
	return s
}

// topLevelDecl parses attributes and a declaration, or a directive.
func (p *parser) topLevelDecl() Decl {
	pos := p.pos
	doc := p.leadComment
	if p.tok == DIRECTIVE {
		d := &Directive{Name: &Ident{p.pos + 1, p.lit[1:]}}
		p.next()
		if p.tok != SEMI && p.tok != EOF {
			d.Arg = p.expr()
		}
		d.Span = p.span(pos)
		return d
	}
	var attrs []*Attribute
	for p.tok == ATTRIBUTE {
		a := &Attribute{Name: &Ident{p.pos + 1, p.lit[1:]}}
		apos := p.pos
		p.next()
		if p.tok == LPAREN {
			p.nested(func() {
				p.next()
				for p.tok != RPAREN {
					a.Args = append(a.Args, p.expr())
					if !p.got(COMMA) {
						break
					}
				}
				p.expectClosing(RPAREN, "attribute arguments")
			})
		}
		a.Span = p.span(apos)
		attrs = append(attrs, a)
		p.got(SEMI)
	}
	var d Decl
	switch p.tok {
	case VAR:
		d = p.varDecl()
	case FUNC:
		d = p.funcDecl()
	case THEOREM:
		d = p.theoremDecl()
	case AXIOM:
		d = p.axiomDecl()
	case TYPE:
		d = p.typeDecl()
	case INSTANCE:
		d = p.instanceDecl()
	default:
		p.unexpected("declaration")
	}
	c := d.Common()
	c.Span = p.span(pos)
	c.Doc, c.Attrs = doc, attrs
	return d
}

// varDecl parses "var spec" or "var ( specs )" (§6.4).
func (p *parser) varDecl() *VarDecl {
	p.expect(VAR)
	d := &VarDecl{}
	if p.got(LPAREN) {
		d.Grouped = true
		for p.tok != RPAREN {
			d.Specs = append(d.Specs, p.varSpec())
			if p.tok != RPAREN {
				p.expect(SEMI)
			}
		}
		p.next()
	} else {
		d.Specs = []VarSpec{p.varSpec()}
	}
	return d
}

// varSpec parses "x, y T" or "[params]".
func (p *parser) varSpec() VarSpec {
	pos, doc := p.pos, p.leadComment
	if p.tok == LBRACK {
		params, _ := p.params(RBRACK, true) // at End() - 1
		return &ImplicitVar{Span: p.span(pos), Doc: doc, Params: params}
	}
	names := p.identList()
	typ := p.expr()
	return &ExplicitVar{Span: p.span(pos), Doc: doc, Names: names, Type: typ}
}

// receiver parses "(name Type)" (§6.5).
func (p *parser) receiver() *Receiver {
	r := &Receiver{}
	p.nested(func() {
		p.expect(LPAREN)
		r.Name = p.ident()
		r.Type = p.expr()
		p.expectClosing(RPAREN, "receiver")
	})
	return r
}

// funcDecl parses "func [recv] name sig result [decreasing] block".
func (p *parser) funcDecl() *FuncDecl {
	p.expect(FUNC)
	d := &FuncDecl{}
	if p.tok == LPAREN {
		d.Recv = p.receiver()
	}
	d.Name = p.ident()
	d.Sig = p.signature()
	if p.tok == LBRACE {
		p.errorf(p.pos, "missing result type: func declarations need one")
	}
	d.Result = p.headerExpr()
	d.Decreasing = p.decreasing()
	if p.tok != LBRACE {
		p.missingBody()
	}
	d.Body = p.block()
	return d
}

// theoremDecl parses "theorem [recv] name sig statement [decreasing]
// tactics".
func (p *parser) theoremDecl() *TheoremDecl {
	p.expect(THEOREM)
	d := &TheoremDecl{}
	if p.tok == LPAREN {
		d.Recv = p.receiver()
	}
	d.Name = p.ident()
	d.Sig = p.signature()
	p.litHeader(bodyLits, func() { d.Statement = p.expr() })
	d.Decreasing = p.decreasing()
	if p.tok != LBRACE {
		p.missingBody()
	}
	d.Body = p.tacticBlock()
	return d
}

func (p *parser) missingBody() {
	if p.tok == SEMI && p.lit == "\n" {
		p.errorf(p.pos, "unexpected newline before {: the body must start on the same line")
	}
	p.unexpected("{")
}

// decreasing parses an optional "decreasing measure [proof {…}]" (§6.9).
func (p *parser) decreasing() *Decreasing {
	if p.tok != DECREASING {
		return nil
	}
	pos := p.pos
	p.next()
	d := &Decreasing{}
	p.litHeader(bodyLits, func() { d.Measure = p.expr() })
	if p.got(PROOF) {
		d.Proof = p.tacticBlock()
	}
	d.Span = p.span(pos)
	return d
}

// axiomDecl parses "axiom [recv] name sig type".
func (p *parser) axiomDecl() *AxiomDecl {
	p.expect(AXIOM)
	d := &AxiomDecl{}
	if p.tok == LPAREN {
		d.Recv = p.receiver()
	}
	d.Name = p.ident()
	d.Sig = p.signature()
	d.Type = p.expr()
	return d
}

// typeDecl parses "type name [params] spec" (§6.7).
func (p *parser) typeDecl() *TypeDecl {
	p.expect(TYPE)
	d := &TypeDecl{Name: p.ident()}
	if p.tok == LBRACK {
		d.Params, d.Rbrack = p.params(RBRACK, true)
	}
	pos := p.pos
	switch p.tok {
	case ASSIGN:
		p.next()
		d.Spec = &Alias{Type: p.expr()}
	case INDUCTIVE:
		p.next()
		spec := &Inductive{}
		if p.tok == LPAREN {
			spec.Indices, spec.Rparen = p.params(RPAREN, false)
		}
		spec.Universe = p.universe()
		p.body("constructor", func() {
			spec.Ctors = append(spec.Ctors, p.ctor())
		})
		d.Spec = spec
	case STRUCT:
		p.next()
		spec := &Struct{Universe: p.universe()}
		p.body("field", func() {
			spec.Fields = append(spec.Fields, p.field())
		})
		d.Spec = spec
	case INTERFACE:
		p.next()
		spec := &Interface{Universe: p.universe()}
		p.body("member", func() {
			spec.Members = append(spec.Members, p.member())
		})
		d.Spec = spec
	default:
		p.unexpected("=, inductive, struct, or interface")
	}
	setSpan(d.Spec, p.span(pos))
	return d
}

func setSpan(s TypeSpec, sp Span) {
	switch s := s.(type) {
	case *Alias:
		s.Span = sp
	case *Inductive:
		s.Span = sp
	case *Struct:
		s.Span = sp
	case *Interface:
		s.Span = sp
	}
}

// universe parses the optional universe before the '{' of a type.
func (p *parser) universe() Expr {
	if p.tok == LBRACE {
		return nil
	}
	return p.headerExpr()
}

// body parses "{ item; item; … }", one item per line.
func (p *parser) body(what string, item func()) {
	if p.tok != LBRACE {
		p.missingBody()
	}
	p.nested(func() {
		p.next()
		for p.tok != RBRACE {
			item()
			if p.tok != RBRACE {
				if p.tok != SEMI {
					p.unexpected("newline or ; after " + what)
				}
				p.next()
			}
		}
		p.next()
	})
}

// ctor parses "name [implicit] [(fields)] [: result]".
func (p *parser) ctor() *Ctor {
	pos, doc := p.pos, p.leadComment // before p.ident() clears it
	c := &Ctor{Doc: doc, Name: p.ident()}
	if p.tok == LBRACK {
		c.Implicit, c.Rbrack = p.params(RBRACK, true)
	}
	if p.tok == LPAREN {
		c.Fields, c.Rparen = p.params(RPAREN, false)
	}
	if p.got(COLON) {
		c.Result = p.expr()
	}
	c.Span = p.span(pos)
	return c
}

// field parses "x, y T" or an embedded field "T[args]".
func (p *parser) field() Field {
	pos, doc := p.pos, p.leadComment
	x := p.expr()
	if p.tok == SEMI || p.tok == RBRACE {
		if !isTypeName(x) {
			p.errorf(pos, "embedded field must be a type name")
		}
		return &EmbeddedField{Span: p.span(pos), Doc: doc, Type: x}
	}
	names := []*Ident{asIdent(x)}
	if names[0] == nil {
		p.unexpected("newline or ; after field")
	}
	for p.got(COMMA) {
		names = append(names, p.ident())
	}
	typ := p.expr()
	return &NamedField{Span: p.span(pos), Doc: doc, Names: names, Type: typ}
}

// member parses an interface member: "name sig result", "x, y T", or an
// embedded interface. An identifier directly followed by '(', or by '[…]'
// and then '(', starts a method (§6.7.4).
func (p *parser) member() Member {
	doc := p.leadComment
	if p.tok == IDENT && (p.peek() == LPAREN || p.peek() == LBRACK && p.afterBrackets() == LPAREN) {
		m := &Method{Doc: doc, Name: p.ident(), Sig: p.signature()}
		m.Result = p.expr()
		return m
	}
	return &FieldMember{p.field()}
}

// lookahead returns a copy of the scanner, positioned after the current
// token, that reports nothing.
func (p *parser) lookahead() Scanner {
	s := p.scanner
	s.err = nil
	return s
}

// peek returns the token after the current one.
func (p *parser) peek() Token {
	s := p.lookahead()
	for {
		if _, tok, _ := s.Scan(); tok != COMMENT {
			return tok
		}
	}
}

// isLit reports whether the braces at the current token, in a header
// context, are a composite literal rather than the block after it:
//   - in a theorem statement or a measure, the body ends a line, and a
//     literal is followed by more of the header;
//   - in if, the block is followed by else;
//   - in switch and cases, the block holds clauses.
func (p *parser) isLit() bool {
	s := p.lookahead()
	scan := func() Token {
		for {
			if _, tok, _ := s.Scan(); tok != COMMENT {
				return tok
			}
		}
	}
	first := scan()
	if p.lits == switchLits || p.lits == casesLits {
		if first == CASE || first == DEFAULT {
			return false
		}
		if first != RBRACE {
			return true
		}
	}
	for depth := 1; ; first = scan() {
		if first == LBRACE {
			depth++
		} else if first == RBRACE {
			if depth--; depth == 0 {
				break
			}
		} else if first == EOF {
			return false
		}
	}
	switch next := scan(); p.lits {
	case ifLits:
		return next != ELSE
	default: // before a body, or {} in switch or cases
		switch next {
		case PERIOD, LBRACK, LBRACE, COMMA, DECREASING, PROOF:
			return true
		}
		return next.Precedence() >= 0
	}
}

// afterBrackets returns the token after the brackets that follow the
// current token.
func (p *parser) afterBrackets() Token {
	s := p.lookahead()
	depth := 0
	for {
		_, tok, _ := s.Scan()
		switch tok {
		case LBRACK:
			depth++
		case RBRACK:
			if depth--; depth == 0 {
				for {
					if _, tok, _ := s.Scan(); tok != COMMENT {
						return tok
					}
				}
			}
		case EOF:
			return EOF
		}
	}
}

// instanceDecl parses "instance name [params] type { members }" (§6.8).
func (p *parser) instanceDecl() *InstanceDecl {
	p.expect(INSTANCE)
	d := &InstanceDecl{Name: p.ident()}
	if p.tok == LBRACK {
		d.Params, d.Rbrack = p.params(RBRACK, true)
	}
	d.Type = p.headerExpr()
	if p.tok != LBRACE {
		p.missingBody()
	}
	d.Lbrace = p.pos
	d.Members = p.elements()
	return d
}
