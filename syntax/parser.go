package syntax

import (
	"fmt"
	"strconv"
)

// A parser builds the AST of one source file (spec §5–§7).
type parser struct {
	file    *File
	scanner Scanner
	errors  []*Error

	// The current token.
	pos Pos
	tok Token
	lit string

	tokEnd  Pos // end of the current token
	prevEnd Pos // end of the previous token

	// Comments.
	comments    []*CommentGroup
	leadComment *CommentGroup // doc comment for the current token, or nil

	// exprLev is the nesting of parentheses and brackets around the
	// current expression, or -1 in a header context (§5.12), where a '{'
	// ends the expression.
	exprLev int

	// lits is the kind of header context in which a composite literal is
	// recognized where its '{' cannot start the block (§5.12).
	lits litHeader

	depth int // nesting of recursive constructs, limited by maxDepth

	declError bool // an error was reported in the current declaration
	lexError  bool // the scanner reported an error in the current token
	syncing   bool // skipping tokens after an error
}

// bailout is panicked to abandon the current declaration after an error.
type bailout struct{}

func (p *parser) init(f *File) {
	p.file = f
	p.scanner.Init(f, p.scanError, ScanComments)
	p.next()
}

func (p *parser) scanError(e *Error) {
	if e.Warning {
		p.errors = append(p.errors, e)
		return
	}
	p.report(e.Pos, e.Msg)
	p.lexError = true
}

// report records an error, unless one was already reported in the
// current declaration.
func (p *parser) report(pos Pos, msg string) {
	if p.declError || p.syncing {
		return
	}
	p.declError = true
	p.errors = append(p.errors, &Error{Pos: pos, Msg: msg})
}

// error reports a syntax error and abandons the declaration.
func (p *parser) error(pos Pos, msg string) {
	p.report(pos, msg)
	panic(bailout{})
}

func (p *parser) errorf(pos Pos, format string, args ...any) {
	p.error(pos, fmt.Sprintf(format, args...))
}

// next advances to the next token, collecting comments as go/parser
// does: a comment group directly before a token, on the line above it,
// is the token's lead comment.
func (p *parser) next() {
	p.prevEnd = p.tokEnd
	p.leadComment = nil
	prev := p.pos
	p.scan()
	if p.tok == COMMENT {
		var g *CommentGroup
		endLine := -1
		if prev.IsValid() && p.line(p.pos) == p.line(prev) {
			g, endLine = p.commentGroup(0) // a line comment
		}
		for p.tok == COMMENT {
			g, endLine = p.commentGroup(1)
		}
		if endLine+1 == p.line(p.pos) {
			p.leadComment = g
		}
	}
	if p.lexError {
		p.lexError = false
		if !p.syncing {
			panic(bailout{}) // the token is complete
		}
	}
}

func (p *parser) scan() {
	p.pos, p.tok, p.lit = p.scanner.Scan()
	p.tokEnd = p.file.Pos(p.scanner.offset)
	if p.tok == SEMI && p.lit == "\n" {
		p.tokEnd = p.pos // an inserted semicolon has no extent
	}
}

// commentGroup collects comments that are at most n lines apart into a
// group. It returns the group and the line where it ends.
func (p *parser) commentGroup(n int) (*CommentGroup, int) {
	g := &CommentGroup{}
	end := p.line(p.pos)
	for p.tok == COMMENT && p.line(p.pos) <= end+n {
		g.List = append(g.List, &Comment{Span{p.pos, p.tokEnd}, p.lit})
		end = p.line(p.tokEnd)
		if p.lit[1] == '/' {
			end = p.line(p.pos) // the end of a line comment is the newline
		}
		p.scan()
	}
	p.comments = append(p.comments, g)
	return g, end
}

func (p *parser) line(pos Pos) int {
	if !pos.IsValid() {
		return 0
	}
	return p.file.Position(pos).Line
}

// tokDesc describes the current token for error messages, as Go does.
func (p *parser) tokDesc() string {
	switch {
	case p.tok == SEMI && p.lit == "\n":
		if p.pos == p.file.Pos(p.file.Size()) {
			return "EOF"
		}
		return "newline"
	case p.tok == IDENT:
		return "name " + p.lit
	case p.tok == INT || p.tok == CHAR || p.tok == STRING:
		return "literal " + p.lit
	case p.tok == DIRECTIVE || p.tok == ATTRIBUTE || p.tok == ILLEGAL:
		return p.lit
	}
	return p.tok.String()
}

// unexpected reports the current token.
func (p *parser) unexpected(expected string) {
	if expected == "" {
		p.errorf(p.pos, "unexpected %s", p.tokDesc())
	}
	p.errorf(p.pos, "unexpected %s, expected %s", p.tokDesc(), expected)
}

// expect consumes a token of kind tok and returns its position.
func (p *parser) expect(tok Token) Pos {
	pos := p.pos
	if p.tok != tok {
		p.unexpected(tok.String())
	}
	p.next()
	return pos
}

// got consumes the current token if it is tok.
func (p *parser) got(tok Token) bool {
	if p.tok == tok {
		p.next()
		return true
	}
	return false
}

// expectClosing consumes a closing bracket, allowing a newline before it
// only after a comma, as Go does.
func (p *parser) expectClosing(tok Token, context string) Pos {
	if p.tok == SEMI && p.lit == "\n" {
		p.errorf(p.pos, "unexpected newline in %s; possibly missing comma or %s", context, tok)
	}
	return p.expect(tok)
}

func (p *parser) span(from Pos) Span { return Span{from, p.prevEnd} }

func (p *parser) ident() *Ident {
	if p.tok != IDENT {
		p.unexpected("name")
	}
	id := &Ident{p.pos, p.lit}
	p.next()
	return id
}

// identList parses "x, y, z".
func (p *parser) identList() []*Ident {
	list := []*Ident{p.ident()}
	for p.got(COMMA) {
		list = append(list, p.ident())
	}
	return list
}

// maxDepth limits nesting, so that deep input cannot exhaust the stack.
const maxDepth = 1000

// enter and leave bracket a recursive construct.
func (p *parser) enter() {
	if p.depth++; p.depth > maxDepth {
		p.errorf(p.pos, "nesting too deep")
	}
}

func (p *parser) leave() { p.depth-- }

// header runs f in a header context (§5.12).
func (p *parser) header(f func()) {
	p.litHeader(noLits, f)
}

// Header contexts that recognize composite literals.
type litHeader int

const (
	noLits     litHeader = iota
	bodyLits             // a theorem statement or a measure, before a body
	ifLits               // the condition of if
	switchLits           // the scrutinees of switch
	casesLits            // the scrutinee of cases
)

// litHeader runs f in a header context of kind k.
func (p *parser) litHeader(k litHeader, f func()) {
	old, lits := p.exprLev, p.lits
	p.exprLev, p.lits = -1, k
	f()
	p.exprLev, p.lits = old, lits
}

// nested runs f inside brackets, where '{' continues expressions again.
func (p *parser) nested(f func()) {
	old := p.exprLev
	p.exprLev = max(old, 0) + 1
	f()
	p.exprLev = old
}

func parseInt(s string) (int, bool) {
	n, err := strconv.ParseInt(s, 0, 32)
	return int(n), err == nil && n >= 0
}

// ParseExpr parses a single expression, as for a REPL or tests. It returns
// nil if there were errors.
func ParseExpr(fset *FileSet, filename string, src []byte) (x Expr, errs []*Error) {
	var p parser
	f := fset.AddFile(filename, src)
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(bailout); !ok {
				panic(r)
			}
			x = nil
		}
		errs = p.errors
	}()
	p.init(f)
	x = p.expr()
	p.got(SEMI)
	if p.tok != EOF {
		p.unexpected("end of expression")
	}
	return x, p.errors
}
