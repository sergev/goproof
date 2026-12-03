// Package cache stores checked packages, so that a later check need not
// elaborate them again (spec §6.1). It is not trusted: what it reads is
// added to the environment through the kernel, which checks it again.
package cache

import (
	"bytes"
	"encoding/gob"
	"errors"
	"fmt"
	"math/big"

	"goproof/kernel"
)

// The encoded form of records. Terms and levels are shared: each distinct
// one is stored once, and refers to its parts by index, which is smaller
// than its own.

type encLevel struct {
	Kind uint8
	A, B int // parts, by index
	Name string
}

type encName struct {
	Pkg   string
	Parts []string
}

type encExpr struct {
	Kind    uint8
	Index   int // of a bound variable or a projection
	Name    int // of a constant or a projection's structure, by index
	Binder  string
	Info    uint8
	Levels  []int
	A, B, C int // parts, by index
	Nat     []byte
	Str     string
}

type encCtor struct {
	Name, Type int
}

type encIndType struct {
	Name, Type int
	Ctors      []encCtor
}

type encRecord struct {
	Kind        uint8
	Name        int
	LevelParams []string
	Type, Value int // -1 for none
	NumParams   int
	Types       []encIndType
}

type encRecords struct {
	Names   []encName
	Levels  []encLevel
	Exprs   []encExpr
	Records []encRecord
	Extra   []int // more terms, by index
}

// encoder builds the tables.
type encoder struct {
	out    encRecords
	names  map[kernel.Name]int
	levels map[*kernel.Level]int
	exprs  map[*kernel.Expr]int
}

// EncodeRecords encodes records of an environment.
func EncodeRecords(recs []kernel.Record) ([]byte, error) { return encode(recs, nil) }

// encode encodes records, and more terms.
func encode(recs []kernel.Record, extra []*kernel.Expr) ([]byte, error) {
	e := &encoder{names: map[kernel.Name]int{}, levels: map[*kernel.Level]int{}, exprs: map[*kernel.Expr]int{}}
	for _, r := range recs {
		if r.Kind > kernel.RecInductive {
			return nil, fmt.Errorf("cache: a built-in record cannot be stored")
		}
		er := encRecord{Kind: uint8(r.Kind), Name: e.name(r.Name), LevelParams: r.LevelParams, Type: -1, Value: -1, NumParams: r.NumParams}
		var err error
		if r.Type != nil {
			if er.Type, err = e.expr(r.Type); err != nil {
				return nil, err
			}
		}
		if r.Value != nil {
			if er.Value, err = e.expr(r.Value); err != nil {
				return nil, err
			}
		}
		for _, it := range r.Types {
			t, err := e.expr(it.Type)
			if err != nil {
				return nil, err
			}
			eit := encIndType{Name: e.name(it.Name), Type: t}
			for _, c := range it.Ctors {
				ct, err := e.expr(c.Type)
				if err != nil {
					return nil, err
				}
				eit.Ctors = append(eit.Ctors, encCtor{e.name(c.Name), ct})
			}
			er.Types = append(er.Types, eit)
		}
		e.out.Records = append(e.out.Records, er)
	}
	for _, x := range extra {
		i, err := e.expr(x)
		if err != nil {
			return nil, err
		}
		e.out.Extra = append(e.out.Extra, i)
	}
	var b bytes.Buffer
	if err := gob.NewEncoder(&b).Encode(&e.out); err != nil {
		return nil, err
	}
	return b.Bytes(), nil
}

func (e *encoder) name(n kernel.Name) int {
	if i, ok := e.names[n]; ok {
		return i
	}
	i := len(e.out.Names)
	e.out.Names = append(e.out.Names, encName{n.Pkg(), n.Parts()})
	e.names[n] = i
	return i
}

func (e *encoder) level(l *kernel.Level) int {
	if i, ok := e.levels[l]; ok {
		return i
	}
	el := encLevel{Kind: uint8(l.Kind()), A: -1, B: -1}
	switch l.Kind() {
	case kernel.LevelSucc:
		a, _ := l.Args()
		el.A = e.level(a)
	case kernel.LevelMax, kernel.LevelIMax:
		a, b := l.Args()
		el.A, el.B = e.level(a), e.level(b)
	case kernel.LevelParam:
		el.Name = l.ParamName()
	}
	i := len(e.out.Levels)
	e.out.Levels = append(e.out.Levels, el)
	e.levels[l] = i
	return i
}

func (e *encoder) expr(x *kernel.Expr) (int, error) {
	if i, ok := e.exprs[x]; ok {
		return i, nil
	}
	n := encExpr{Kind: uint8(x.Kind()), A: -1, B: -1, C: -1}
	var err error
	sub := func(y *kernel.Expr) int {
		if err != nil {
			return -1
		}
		var i int
		i, err = e.expr(y)
		return i
	}
	switch x.Kind() {
	case kernel.KBVar:
		n.Index = x.Index()
	case kernel.KFVar:
		return 0, fmt.Errorf("cache: a free variable in a declaration")
	case kernel.KSort:
		n.Levels = []int{e.level(x.SortLevel())}
	case kernel.KConst:
		n.Name = e.name(x.ConstName())
		for _, l := range x.Levels() {
			n.Levels = append(n.Levels, e.level(l))
		}
	case kernel.KApp:
		n.A, n.B = sub(x.Fn()), sub(x.Arg())
	case kernel.KLam, kernel.KPi:
		n.Binder, n.Info = x.Name(), uint8(x.Info())
		n.A, n.B = sub(x.Type()), sub(x.Body())
	case kernel.KLet:
		n.Binder = x.Name()
		n.A, n.B, n.C = sub(x.Type()), sub(x.Value()), sub(x.Body())
	case kernel.KNatLit:
		n.Nat = x.Nat().Bytes()
	case kernel.KStrLit:
		n.Str = x.Str()
	case kernel.KProj:
		n.Name, n.Index = e.name(x.ConstName()), x.Index()
		n.A = sub(x.Arg())
	}
	if err != nil {
		return 0, err
	}
	i := len(e.out.Exprs)
	e.out.Exprs = append(e.out.Exprs, n)
	e.exprs[x] = i
	return i, nil
}

var errCorrupt = errors.New("cache: corrupt records")

// DecodeRecords decodes records that EncodeRecords encoded. It returns an
// error for any input that is not such an encoding; it does not check the
// records, which Replay does.
func DecodeRecords(data []byte) (recs []kernel.Record, err error) {
	recs, _, err = decode(data)
	return recs, err
}

// decode decodes records, and more terms.
func decode(data []byte) (recs []kernel.Record, extra []*kernel.Expr, err error) {
	var in encRecords
	if err := gob.NewDecoder(bytes.NewReader(data)).Decode(&in); err != nil {
		return nil, nil, err
	}
	// The kernel's constructors panic on malformed names.
	defer func() {
		if r := recover(); r != nil {
			recs, extra, err = nil, nil, fmt.Errorf("%w: %v", errCorrupt, r)
		}
	}()
	names := make([]kernel.Name, len(in.Names))
	for i, n := range in.Names {
		names[i] = kernel.MkName(n.Pkg, n.Parts...)
	}
	name := func(i int) (kernel.Name, error) {
		if i < 0 || i >= len(names) {
			return kernel.Name{}, errCorrupt
		}
		return names[i], nil
	}
	levels := make([]*kernel.Level, len(in.Levels))
	for i, l := range in.Levels {
		part := func(j int) (*kernel.Level, error) {
			if j < 0 || j >= i {
				return nil, errCorrupt
			}
			return levels[j], nil
		}
		switch kernel.LevelKind(l.Kind) {
		case kernel.LevelZero:
			levels[i] = kernel.LZero()
		case kernel.LevelSucc:
			a, err := part(l.A)
			if err != nil {
				return nil, nil, err
			}
			levels[i] = kernel.LSucc(a)
		case kernel.LevelMax, kernel.LevelIMax:
			a, err := part(l.A)
			if err != nil {
				return nil, nil, err
			}
			b, err := part(l.B)
			if err != nil {
				return nil, nil, err
			}
			if kernel.LevelKind(l.Kind) == kernel.LevelMax {
				levels[i] = kernel.LMax(a, b)
			} else {
				levels[i] = kernel.LIMax(a, b)
			}
		case kernel.LevelParam:
			if l.Name == "" {
				return nil, nil, errCorrupt
			}
			levels[i] = kernel.LParam(l.Name)
		default:
			return nil, nil, errCorrupt
		}
	}
	level := func(j int) (*kernel.Level, error) {
		if j < 0 || j >= len(levels) {
			return nil, errCorrupt
		}
		return levels[j], nil
	}
	exprs := make([]*kernel.Expr, len(in.Exprs))
	for i, x := range in.Exprs {
		part := func(j int) (*kernel.Expr, error) {
			if j < 0 || j >= i {
				return nil, errCorrupt
			}
			return exprs[j], nil
		}
		var ls []*kernel.Level
		for _, j := range x.Levels {
			l, err := level(j)
			if err != nil {
				return nil, nil, err
			}
			ls = append(ls, l)
		}
		var a, b, c *kernel.Expr
		var err error
		switch kernel.ExprKind(x.Kind) {
		case kernel.KApp, kernel.KLam, kernel.KPi, kernel.KLet:
			if a, err = part(x.A); err == nil {
				b, err = part(x.B)
			}
			if err == nil && kernel.ExprKind(x.Kind) == kernel.KLet {
				c, err = part(x.C)
			}
		case kernel.KProj:
			a, err = part(x.A)
		}
		if err != nil {
			return nil, nil, err
		}
		switch kernel.ExprKind(x.Kind) {
		case kernel.KBVar:
			if x.Index < 0 {
				return nil, nil, errCorrupt
			}
			exprs[i] = kernel.BVar(x.Index)
		case kernel.KSort:
			if len(ls) != 1 {
				return nil, nil, errCorrupt
			}
			exprs[i] = kernel.Sort(ls[0])
		case kernel.KConst:
			n, err := name(x.Name)
			if err != nil {
				return nil, nil, err
			}
			exprs[i] = kernel.Const(n, ls...)
		case kernel.KApp:
			exprs[i] = kernel.App(a, b)
		case kernel.KLam:
			exprs[i] = kernel.Lam(x.Binder, kernel.BinderInfo(x.Info), a, b)
		case kernel.KPi:
			exprs[i] = kernel.Pi(x.Binder, kernel.BinderInfo(x.Info), a, b)
		case kernel.KLet:
			exprs[i] = kernel.Let(x.Binder, a, b, c)
		case kernel.KNatLit:
			exprs[i] = kernel.NatLit(new(big.Int).SetBytes(x.Nat))
		case kernel.KStrLit:
			exprs[i] = kernel.StrLit(x.Str)
		case kernel.KProj:
			n, err := name(x.Name)
			if err != nil {
				return nil, nil, err
			}
			if x.Index < 0 {
				return nil, nil, errCorrupt
			}
			exprs[i] = kernel.Proj(n, x.Index, a)
		default:
			return nil, nil, errCorrupt
		}
	}
	expr := func(j int) (*kernel.Expr, error) {
		if j < 0 || j >= len(exprs) {
			return nil, errCorrupt
		}
		return exprs[j], nil
	}
	for _, r := range in.Records {
		n, err := name(r.Name)
		if err != nil {
			return nil, nil, err
		}
		rec := kernel.Record{Kind: kernel.RecordKind(r.Kind), Name: n, LevelParams: r.LevelParams, NumParams: r.NumParams}
		if r.Type >= 0 {
			if rec.Type, err = expr(r.Type); err != nil {
				return nil, nil, err
			}
		}
		if r.Value >= 0 {
			if rec.Value, err = expr(r.Value); err != nil {
				return nil, nil, err
			}
		}
		for _, it := range r.Types {
			n, err := name(it.Name)
			if err != nil {
				return nil, nil, err
			}
			t, err := expr(it.Type)
			if err != nil {
				return nil, nil, err
			}
			kit := kernel.IndType{Name: n, Type: t}
			for _, c := range it.Ctors {
				cn, err := name(c.Name)
				if err != nil {
					return nil, nil, err
				}
				ct, err := expr(c.Type)
				if err != nil {
					return nil, nil, err
				}
				kit.Ctors = append(kit.Ctors, kernel.Ctor{Name: cn, Type: ct})
			}
			rec.Types = append(rec.Types, kit)
		}
		switch rec.Kind {
		case kernel.RecAxiom, kernel.RecDefinition, kernel.RecTheorem:
			if rec.Type == nil || (rec.Kind != kernel.RecAxiom) != (rec.Value != nil) {
				return nil, nil, errCorrupt
			}
		case kernel.RecInductive:
			if len(rec.Types) == 0 {
				return nil, nil, errCorrupt
			}
		default:
			return nil, nil, errCorrupt
		}
		recs = append(recs, rec)
	}
	for _, j := range in.Extra {
		x, err := expr(j)
		if err != nil {
			return nil, nil, err
		}
		extra = append(extra, x)
	}
	return recs, extra, nil
}
