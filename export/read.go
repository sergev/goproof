package export

import (
	"bufio"
	"fmt"
	"io"
	"math/big"
	"strconv"
	"strings"

	"goproof/kernel"
)

// Read reads an export and returns its records. It checks the syntax of
// the format only; replaying the records checks the rest.
func Read(r io.Reader) (recs []kernel.Record, err error) {
	rd := &reader{in: bufio.NewReader(r)}
	defer func() {
		if e := recover(); e != nil {
			bad, ok := e.(badLine)
			if !ok {
				panic(e)
			}
			recs, err = nil, fmt.Errorf("line %d: %s", rd.line, string(bad))
		}
	}()
	if rd.next(); rd.text != Header {
		rd.fail("not an export: the header is not %q", Header)
	}
	for rd.next() {
		rd.item(&recs)
	}
	return recs, nil
}

// badLine is the panic of a malformed line.
type badLine string

// entry is a numbered entry: a name, a level, or a term.
type entry struct {
	name  kernel.Name
	level *kernel.Level
	expr  *kernel.Expr
}

type reader struct {
	in      *bufio.Reader
	line    int    // number of the current line, from 1
	text    string // the current line
	pos     int    // in text
	entries []entry
	eof     bool
}

func (rd *reader) fail(format string, args ...any) {
	panic(badLine(fmt.Sprintf(format, args...)))
}

// next reads the next line, and reports whether there is one.
func (rd *reader) next() bool {
	if rd.eof {
		return false
	}
	s, err := rd.in.ReadString('\n')
	if err == io.EOF && s == "" {
		if rd.line == 0 {
			rd.line++
			rd.fail("empty file")
		}
		rd.eof = true
		return false
	}
	rd.line++
	if err == io.EOF {
		rd.fail("the line does not end with a newline")
	} else if err != nil {
		rd.fail("%v", err)
	}
	rd.text, rd.pos = s[:len(s)-1], 0
	return true
}

// more reports whether the line has another field.
func (rd *reader) more() bool { return rd.pos < len(rd.text) }

// field returns the next field of the line.
func (rd *reader) field() string {
	if !rd.more() {
		rd.fail("a field is missing")
	}
	if rd.pos > 0 {
		if rd.text[rd.pos] != ' ' {
			rd.fail("fields must be separated by one space")
		}
		rd.pos++
	}
	s := rd.text[rd.pos:]
	var f string
	if strings.HasPrefix(s, `"`) {
		q, err := strconv.QuotedPrefix(s)
		if err != nil {
			rd.fail("bad string")
		}
		f = q
	} else if i := strings.IndexByte(s, ' '); i >= 0 {
		f = s[:i]
	} else {
		f = s
	}
	if f == "" {
		rd.fail("fields must be separated by one space")
	}
	rd.pos += len(f)
	return f
}

// end checks that the line has no more fields.
func (rd *reader) end() {
	if rd.more() {
		rd.fail("extra fields")
	}
}

func (rd *reader) str() string {
	f := rd.field()
	if f[0] != '"' {
		rd.fail("a string is expected")
	}
	s, err := strconv.Unquote(f)
	if err != nil {
		rd.fail("bad string")
	}
	return s
}

// digits returns a decimal number: no sign, no leading zeros.
func (rd *reader) digits() string {
	f := rd.field()
	for _, c := range f {
		if c < '0' || c > '9' {
			rd.fail("a number is expected")
		}
	}
	if len(f) > 1 && f[0] == '0' {
		rd.fail("a number has leading zeros")
	}
	return f
}

func (rd *reader) int() int {
	n, err := strconv.ParseInt(rd.digits(), 10, 63)
	if err != nil {
		rd.fail("number out of range")
	}
	return int(n)
}

// ref returns the entry an index refers to.
func (rd *reader) ref() entry {
	i := rd.int()
	if i >= len(rd.entries) {
		rd.fail("entry %d is not defined", i)
	}
	return rd.entries[i]
}

func (rd *reader) name() kernel.Name {
	e := rd.ref()
	if e.name.IsAnon() {
		rd.fail("a name is expected")
	}
	return e.name
}

func (rd *reader) level() *kernel.Level {
	e := rd.ref()
	if e.level == nil {
		rd.fail("a level is expected")
	}
	return e.level
}

func (rd *reader) expr() *kernel.Expr {
	e := rd.ref()
	if e.expr == nil {
		rd.fail("a term is expected")
	}
	return e.expr
}

func (rd *reader) info() kernel.BinderInfo {
	switch rd.field() {
	case "d":
		return kernel.BDefault
	case "i":
		return kernel.BImplicit
	case "s":
		return kernel.BInstImplicit
	}
	rd.fail("bad binder info")
	return 0
}

// params reads the level parameters at the end of a line.
func (rd *reader) params() []string {
	var ps []string
	for rd.more() {
		ps = append(ps, rd.str())
	}
	return ps
}

// item reads a line: an entry or a record.
func (rd *reader) item(recs *[]kernel.Record) {
	f := rd.field()
	if f[0] >= '0' && f[0] <= '9' {
		rd.pos = 0
		if rd.int() != len(rd.entries) {
			rd.fail("entry %d is expected", len(rd.entries))
		}
		rd.entries = append(rd.entries, rd.entry())
		rd.end()
		return
	}
	r := kernel.Record{}
	switch f {
	case "axiom", "def", "theorem":
		r.Kind = map[string]kernel.RecordKind{"axiom": kernel.RecAxiom, "def": kernel.RecDefinition, "theorem": kernel.RecTheorem}[f]
		r.Name, r.Type = rd.name(), rd.expr()
		if f != "axiom" {
			r.Value = rd.expr()
		}
		r.LevelParams = rd.params()
	case "inductive":
		r.Kind = kernel.RecInductive
		r.NumParams = rd.int()
		n := rd.int()
		if n == 0 {
			rd.fail("an inductive group has no types")
		}
		r.LevelParams = rd.params()
		for range n {
			if !rd.next() || rd.field() != "type" {
				rd.fail("a type of the group is expected")
			}
			it := kernel.IndType{Name: rd.name(), Type: rd.expr()}
			nc := rd.int()
			rd.end()
			for range nc {
				if !rd.next() || rd.field() != "ctor" {
					rd.fail("a constructor is expected")
				}
				it.Ctors = append(it.Ctors, kernel.Ctor{Name: rd.name(), Type: rd.expr()})
				rd.end()
			}
			r.Types = append(r.Types, it)
		}
		r.Name = r.Types[0].Name
	case "initnat":
		r.Kind = kernel.RecInitNat
	case "initstring":
		r.Kind = kernel.RecInitString
	case "quot":
		r.Kind = kernel.RecQuot
	default:
		rd.fail("unknown record %q", f)
	}
	rd.end()
	*recs = append(*recs, r)
}

// entry reads the item of an entry.
func (rd *reader) entry() entry {
	switch k := rd.field(); k {
	case "name":
		pkg := rd.str()
		if strings.Contains(pkg, `"`) {
			rd.fail("bad package path")
		}
		var parts []string
		for rd.more() {
			p := rd.str()
			if p == "" || strings.ContainsAny(p, `."`) {
				rd.fail("bad name component")
			}
			parts = append(parts, p)
		}
		if len(parts) == 0 {
			rd.fail("a name has no components")
		}
		return entry{name: kernel.MkName(pkg, parts...)}
	case "zero":
		return entry{level: kernel.LZero()}
	case "succ":
		return entry{level: kernel.LSucc(rd.level())}
	case "max":
		return entry{level: kernel.LMax(rd.level(), rd.level())}
	case "imax":
		return entry{level: kernel.LIMax(rd.level(), rd.level())}
	case "param":
		return entry{level: kernel.LParam(rd.str())}
	case "bvar":
		return entry{expr: kernel.BVar(rd.int())}
	case "sort":
		return entry{expr: kernel.Sort(rd.level())}
	case "const":
		n := rd.name()
		var ls []*kernel.Level
		for rd.more() {
			ls = append(ls, rd.level())
		}
		return entry{expr: kernel.Const(n, ls...)}
	case "app":
		return entry{expr: kernel.App(rd.expr(), rd.expr())}
	case "lam", "pi":
		bi, name := rd.info(), rd.str()
		ty, body := rd.expr(), rd.expr()
		if k == "lam" {
			return entry{expr: kernel.Lam(name, bi, ty, body)}
		}
		return entry{expr: kernel.Pi(name, bi, ty, body)}
	case "let":
		name := rd.str()
		return entry{expr: kernel.Let(name, rd.expr(), rd.expr(), rd.expr())}
	case "nat":
		n, _ := new(big.Int).SetString(rd.digits(), 10)
		return entry{expr: kernel.NatLit(n)}
	case "str":
		return entry{expr: kernel.StrLit(rd.str())}
	case "proj":
		return entry{expr: kernel.Proj(rd.name(), rd.int(), rd.expr())}
	default:
		rd.fail("unknown entry %q", k)
	}
	return entry{}
}
