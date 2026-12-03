// Package format prints Goproof source in its canonical style, as gofmt
// does for Go (doc/Language_Specification.md, §4.6). The style has no options.
package format

import (
	"bytes"
	"fmt"
	"io"
	"strings"
	"text/tabwriter"

	"goproof/syntax"
)

// Source formats a source file. It fails if the file has syntax errors.
func Source(filename string, src []byte) ([]byte, error) {
	fset := syntax.NewFileSet()
	f, errs := syntax.ParseFile(fset, filename, src)
	for _, e := range errs {
		if !e.Warning {
			return nil, fmt.Errorf("%s: %s", fset.Position(e.Pos), e.Msg)
		}
	}
	var buf bytes.Buffer
	if err := Node(&buf, fset, f); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

// Node writes a parsed source file in canonical form.
func Node(w io.Writer, fset *syntax.FileSet, f *syntax.SourceFile) error {
	for _, d := range f.Decls {
		if _, bad := d.(*syntax.BadDecl); bad {
			return fmt.Errorf("%s: cannot format a declaration with errors", fset.Position(d.Pos()))
		}
	}
	p := &printer{fset: fset}
	for _, g := range f.Comments {
		p.comments = append(p.comments, g.List...)
	}
	p.file(f)
	tw := tabwriter.NewWriter(w, 0, 8, 1, ' ', tabwriter.DiscardEmptyColumns|tabwriter.TabIndent|tabwriter.StripEscape)
	if _, err := tw.Write(p.buf.Bytes()); err != nil {
		return err
	}
	return tw.Flush()
}

// A printer writes tokens, tabs that separate aligned cells, and
// newlines; text/tabwriter does the alignment.
type printer struct {
	fset *syntax.FileSet
	buf  bytes.Buffer

	indent    int
	lineStart bool // nothing written on the current line yet
	pendingNL bool // a line comment ended the line
	lastLine  int  // source line of the last element written

	// The last newline written, and the indentation of its line. Where the
	// indentation changes, the newline becomes a form feed, which ends
	// tabwriter's column blocks: otherwise the indentation of a deeper line
	// would be padded to the width of cells above it.
	lastNL     int
	lastIndent int

	comments []*syntax.Comment
	next     int // index of the next comment to write
}

// esc brackets text that tabwriter passes through unchanged.
const esc = "\xff" // tabwriter.Escape

func (p *printer) line(pos syntax.Pos) int {
	if !pos.IsValid() {
		return 0
	}
	return p.fset.Position(pos).Line
}

// sameLine reports whether two positions are on the same source line.
func (p *printer) sameLine(a, b syntax.Pos) bool { return p.line(a) == p.line(b) }

// write writes text. Tabs, form feeds, and vertical tabs in it are escaped,
// so tabwriter does not take them as cell or line breaks.
func (p *printer) write(s string) {
	if p.pendingNL {
		p.nl()
		s = strings.TrimLeft(s, " ")
	}
	if p.lineStart {
		if p.indent != p.lastIndent && p.lastNL < p.buf.Len() && p.buf.Bytes()[p.lastNL] == '\n' {
			p.buf.Bytes()[p.lastNL] = '\f'
		}
		p.lastIndent = p.indent
		p.buf.WriteString(strings.Repeat("\t", p.indent))
		p.lineStart = false
	}
	if strings.ContainsAny(s, "\t\f\v") {
		s = esc + s + esc
	}
	p.buf.WriteString(s)
}

// cell ends an aligned cell.
func (p *printer) cell() {
	if !p.lineStart && !p.pendingNL {
		p.buf.WriteByte('\t')
	}
}

func (p *printer) nl() {
	p.lastNL = p.buf.Len()
	p.buf.WriteByte('\n')
	p.lineStart, p.pendingNL = true, false
}

// breakColumns ends tabwriter's column blocks at the last newline, so
// that the lines before it align separately from those after it.
func (p *printer) breakColumns() {
	if p.lastNL < p.buf.Len() && p.buf.Bytes()[p.lastNL] == '\n' {
		p.buf.Bytes()[p.lastNL] = '\f'
	}
}

// mark records that the source up to end has been written.
func (p *printer) mark(end syntax.Pos) {
	if l := p.line(end); l > 0 {
		p.lastLine = l
	}
}

// flush writes the comments before pos: on the line of the last element
// as trailing comments, and otherwise on lines of their own.
func (p *printer) flush(pos syntax.Pos) {
	for p.next < len(p.comments) && (!pos.IsValid() || p.comments[p.next].Pos() < pos) {
		c := p.comments[p.next]
		p.next++
		line := p.line(c.Pos())
		lineComment := strings.HasPrefix(c.Text, "//")
		switch {
		case !p.lineStart && !p.pendingNL && line == p.lastLine && lineComment:
			p.cell()
			p.write(c.Text)
			p.pendingNL = true
		case !p.lineStart && !p.pendingNL && line == p.lastLine:
			p.write(" " + c.Text + " ")
		default:
			if !p.lineStart {
				p.nl()
			}
			if p.lastLine > 0 && line > p.lastLine+1 && p.buf.Len() > 0 {
				p.nl()
			}
			p.writeComment(c.Text)
			p.nl()
		}
		p.mark(c.End())
	}
}

// writeComment writes a comment as it is; the lines of a general comment
// keep their own indentation.
func (p *printer) writeComment(text string) {
	lines := strings.Split(text, "\n")
	p.write(lines[0])
	for _, l := range lines[1:] {
		p.buf.WriteString("\n" + esc + l + esc)
	}
}

// at writes the comments before pos, where an element starts.
func (p *printer) at(pos syntax.Pos) {
	p.flush(pos)
	p.mark(pos)
}

// linebreak starts the element at pos on a new line, after the comments
// before it, keeping one blank line where the source has one.
func (p *printer) linebreak(pos syntax.Pos, first bool) {
	p.flush(pos)
	if !p.lineStart {
		p.nl()
	}
	if !first && p.lastLine > 0 && p.line(pos) > p.lastLine+1 {
		p.nl()
	}
}

// commentsIn reports whether a comment lies within [from, to).
func (p *printer) commentsIn(from, to syntax.Pos) bool {
	for _, c := range p.comments[p.next:] {
		if c.Pos() >= to {
			return false
		}
		if c.Pos() >= from {
			return true
		}
	}
	return false
}

// multiLine reports whether a bracketed construct is written on several
// lines: if it spans lines in the source, contains comments, or contains
// a construct that is always written on several lines.
func (p *printer) multiLine(from, to syntax.Pos, items ...syntax.Node) bool {
	if !p.sameLine(from, to) || p.commentsIn(from, to) {
		return true
	}
	for _, n := range items {
		if alwaysMultiLine(n) {
			return true
		}
	}
	return false
}

// alwaysMultiLine reports whether n contains a switch, a case block, or a
// calc, which have one clause or step per line, unless they have none.
func alwaysMultiLine(n syntax.Node) bool {
	found := false
	syntax.Inspect(n, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Switch:
			found = len(n.Clauses) > 0
		case *syntax.CaseBlock:
			found = len(n.Cases) > 0
		case *syntax.Calc:
			found = true
		}
		return !found
	})
	return found
}

// Source files and declarations.

func (p *printer) file(f *syntax.SourceFile) {
	p.lineStart = true
	p.linebreak(f.Package, false)
	if p.commentsIn(f.Package, f.Name.Pos()) {
		// Comments between the keyword and the name stay there, so
		// that they keep their grouping.
		p.write("package")
		p.mark(f.Package)
		p.flush(f.Name.Pos())
		if b := p.buf.Bytes(); p.lineStart || p.pendingNL || b[len(b)-1] == ' ' {
			p.write(f.Name.Name)
		} else {
			p.write(" " + f.Name.Name)
		}
	} else {
		p.write("package " + f.Name.Name)
	}
	p.mark(f.Name.End())
	for _, d := range f.Imports {
		p.linebreak(d.Pos(), false)
		p.importDecl(d)
	}
	for _, d := range f.Decls {
		p.linebreak(d.Pos(), false)
		p.decl(d)
	}
	p.flush(syntax.NoPos)
	if !p.lineStart {
		p.nl()
	}
}

func (p *printer) importDecl(d *syntax.ImportDecl) {
	p.write("import ")
	if !d.Grouped {
		p.importSpec(d.Specs[0])
		return
	}
	p.write("(")
	p.mark(d.Pos())
	p.indent++
	for i, s := range d.Specs {
		p.linebreak(s.Pos(), i == 0)
		p.importSpec(s)
	}
	p.closing(d.End())
}

// closing writes the closing bracket at end-1 of a multi-line construct.
func (p *printer) closing(end syntax.Pos) {
	close := end - 1
	p.flush(close)
	p.indent--
	if !p.lineStart {
		p.nl()
	}
	p.write(p.closer(close))
	p.mark(end)
}

// closer returns the closing bracket at pos.
func (p *printer) closer(pos syntax.Pos) string {
	f := p.fset.File(pos)
	if f == nil {
		return "}"
	}
	return string(f.Src()[f.Offset(pos)])
}

func (p *printer) importSpec(s *syntax.ImportSpec) {
	p.at(s.Pos())
	switch n := s.Name.(type) {
	case *syntax.NamedImport:
		p.write(n.Name.Name + " ")
	case *syntax.DotImport:
		p.write(". ")
	}
	p.write(s.PathText)
	p.mark(s.End())
}

func (p *printer) decl(d syntax.Decl) {
	p.at(d.Pos())
	c := d.Common()
	for i, a := range c.Attrs {
		p.at(a.Pos())
		p.write("@" + a.Name.Name)
		if a.Args != nil {
			p.write("(")
			p.exprs(a.Args, 1)
			p.write(")")
		}
		p.mark(a.End())
		next := d.Pos()
		if i+1 < len(c.Attrs) {
			next = c.Attrs[i+1].Pos()
		} else {
			next = declKeyword(d)
		}
		// Attributes go on lines of their own.
		if next.IsValid() {
			p.linebreak(next, true)
		} else {
			p.nl()
		}
	}
	p.mark(declKeyword(d))
	switch d := d.(type) {
	case *syntax.VarDecl:
		p.write("var ")
		if !d.Grouped {
			p.varSpec(d.Specs[0], false)
			break
		}
		p.write("(")
		if len(d.Specs) > 0 {
			p.mark(d.Specs[0].Pos() - 1)
		}
		p.indent++
		for i, s := range d.Specs {
			p.linebreak(s.Pos(), i == 0)
			p.varSpec(s, true)
		}
		p.closing(d.End())
	case *syntax.FuncDecl:
		p.write("func ")
		p.recv(d.Recv)
		p.write(d.Name.Name)
		p.signature(d.Sig)
		p.write(" ")
		p.expr(d.Result)
		p.decreasing(d.Decreasing)
		p.write(" ")
		p.block(d.Body)
	case *syntax.TheoremDecl:
		p.write("theorem ")
		p.recv(d.Recv)
		p.write(d.Name.Name)
		p.signature(d.Sig)
		p.write(" ")
		p.expr(d.Statement)
		p.decreasing(d.Decreasing)
		p.write(" ")
		p.tacticBlock(d.Body)
	case *syntax.AxiomDecl:
		p.write("axiom ")
		p.recv(d.Recv)
		p.write(d.Name.Name)
		p.signature(d.Sig)
		p.write(" ")
		p.expr(d.Type)
	case *syntax.TypeDecl:
		p.write("type " + d.Name.Name)
		if d.Params != nil {
			p.params("[", d.Params, "]", d.Rbrack)
		}
		p.write(" ")
		p.typeSpec(d.Spec)
	case *syntax.InstanceDecl:
		p.write("instance " + d.Name.Name)
		if d.Params != nil {
			p.params("[", d.Params, "]", d.Rbrack)
		}
		p.write(" ")
		p.expr(d.Type)
		p.write(" ")
		p.elements(d.Lbrace, d.Members, d.End())
	case *syntax.Directive:
		p.write("#" + d.Name.Name)
		if d.Arg != nil {
			p.write(" ")
			p.expr(d.Arg)
		}
	}
	p.mark(d.End())
}

// declKeyword returns the position of a declaration's keyword, after its
// attributes.
func declKeyword(d syntax.Decl) syntax.Pos {
	switch d := d.(type) {
	case *syntax.FuncDecl:
		return d.Name.Pos() // the keyword is on the name's line
	case *syntax.TheoremDecl:
		return d.Name.Pos()
	case *syntax.AxiomDecl:
		return d.Name.Pos()
	case *syntax.TypeDecl:
		return d.Name.Pos()
	case *syntax.InstanceDecl:
		return d.Name.Pos()
	case *syntax.VarDecl:
		if len(d.Specs) > 0 && !d.Grouped {
			return d.Specs[0].Pos()
		}
	}
	return syntax.NoPos
}

func (p *printer) recv(r *syntax.Receiver) {
	if r == nil {
		return
	}
	p.write("(" + r.Name.Name + " ")
	p.expr(r.Type)
	p.write(") ")
}

func (p *printer) decreasing(d *syntax.Decreasing) {
	if d == nil {
		return
	}
	p.write(" decreasing ")
	p.expr(d.Measure)
	if d.Proof != nil {
		p.write(" proof ")
		p.tacticBlock(d.Proof)
	}
}

// varSpec writes a variable specification; in a group, the types align.
func (p *printer) varSpec(s syntax.VarSpec, grouped bool) {
	p.at(s.Pos())
	switch s := s.(type) {
	case *syntax.ExplicitVar:
		p.write(idents(s.Names))
		if grouped {
			p.cell()
		} else {
			p.write(" ")
		}
		p.expr(s.Type)
	case *syntax.ImplicitVar:
		p.params("[", s.Params, "]", s.End()-1)
	}
	p.mark(s.End())
}

func (p *printer) typeSpec(s syntax.TypeSpec) {
	switch s := s.(type) {
	case *syntax.Alias:
		p.write("= ")
		p.expr(s.Type)
	case *syntax.Inductive:
		p.write("inductive")
		if s.Indices != nil {
			p.params("(", s.Indices, ")", s.Rparen)
		}
		p.universe(s.Universe)
		p.write(" {")
		p.indent++
		for i, c := range s.Ctors {
			p.linebreak(c.Pos(), i == 0)
			p.write(c.Name.Name)
			if c.Implicit != nil {
				p.params("[", c.Implicit, "]", c.Rbrack)
			}
			if c.Fields != nil {
				p.params("(", c.Fields, ")", c.Rparen)
			}
			if c.Result != nil {
				p.cell()
				p.write(": ")
				p.expr(c.Result)
			}
			p.mark(c.End())
		}
		p.closing(s.End())
	case *syntax.Struct:
		p.write("struct")
		p.universe(s.Universe)
		p.write(" {")
		p.indent++
		for i, f := range s.Fields {
			p.linebreak(f.Pos(), i == 0)
			p.field(f)
		}
		p.closing(s.End())
	case *syntax.Interface:
		p.write("interface")
		p.universe(s.Universe)
		p.write(" {")
		p.indent++
		for i, m := range s.Members {
			p.linebreak(m.Pos(), i == 0)
			switch m := m.(type) {
			case *syntax.Method:
				p.write(m.Name.Name)
				p.signature(m.Sig)
				p.write(" ")
				p.expr(m.Result)
				p.mark(m.End())
			case *syntax.FieldMember:
				p.field(m.Field)
			}
		}
		p.closing(s.End())
	}
}

func (p *printer) universe(u syntax.Expr) {
	if u != nil {
		p.write(" ")
		p.expr(u)
	}
}

func (p *printer) field(f syntax.Field) {
	switch f := f.(type) {
	case *syntax.NamedField:
		p.write(idents(f.Names))
		p.cell()
		p.expr(f.Type)
	case *syntax.EmbeddedField:
		p.expr(f.Type)
	}
	p.mark(f.End())
}

func idents(ids []*syntax.Ident) string {
	var s []string
	for _, id := range ids {
		s = append(s, id.Name)
	}
	return strings.Join(s, ", ")
}

func (p *printer) signature(sig *syntax.Signature) {
	if sig.Implicit != nil {
		p.params("[", sig.Implicit, "]", sig.Rbrack)
	}
	p.params("(", sig.Explicit, ")", sig.Rparen)
}

// params writes a parameter list, whose closer is at end. Comments in it
// stay in it; a line comment before the closer needs a comma before it, or
// the newline after it would end the last parameter.
func (p *printer) params(open string, list []*syntax.ParamDecl, close string, end syntax.Pos) {
	if len(list) > 0 && (!p.sameLine(paramPos(list[0]), end) || p.commentsIn(paramPos(list[0]), end)) {
		p.paramLines(open, list, close, end)
		return
	}
	p.write(open)
	for i, d := range list {
		if i > 0 {
			p.write(",")
		}
		for j, id := range d.Names {
			if j > 0 {
				p.write(",")
			}
			p.at(id.Pos())
			if i > 0 || j > 0 {
				p.write(" ")
			}
			p.write(id.Name)
		}
		if d.Level {
			p.write(" Level")
		}
		if d.Type != nil {
			if d.Names != nil || i > 0 {
				p.write(" ")
			}
			p.expr(d.Type)
		}
	}
	if len(list) > 0 && p.lineCommentBefore(end) {
		p.write(",")
	}
	p.flush(end)
	p.write(close)
	p.mark(end)
}

// paramLines writes a parameter list that spans lines in the source as
// gofmt does: a group of parameters per line, each with a comma, and the
// closer on a line of its own.
func (p *printer) paramLines(open string, list []*syntax.ParamDecl, close string, end syntax.Pos) {
	p.write(open)
	p.indent++
	for i, d := range list {
		p.linebreak(paramPos(d), i == 0)
		for j, id := range d.Names {
			if j > 0 {
				p.write(", ")
			}
			p.at(id.Pos())
			p.write(id.Name)
		}
		if d.Level {
			p.write(" Level")
		}
		if d.Type != nil {
			if d.Names != nil {
				p.write(" ")
			}
			p.expr(d.Type)
		}
		p.write(",")
	}
	p.flush(end)
	p.indent--
	if !p.lineStart {
		p.nl()
	}
	p.write(close)
	p.mark(end)
}

// paramPos returns the position of a parameter group.
func paramPos(d *syntax.ParamDecl) syntax.Pos {
	if len(d.Names) > 0 {
		return d.Names[0].Pos()
	}
	return d.Type.Pos()
}

// lineCommentBefore reports whether a line comment is still to be written
// before pos.
func (p *printer) lineCommentBefore(pos syntax.Pos) bool {
	for _, c := range p.comments[p.next:] {
		if c.Pos() >= pos {
			break
		}
		if strings.HasPrefix(c.Text, "//") {
			return true
		}
	}
	return false
}
