package kernel

import "slices"

// RecordKind is the kind of a recorded declaration.
type RecordKind uint8

const (
	RecAxiom RecordKind = iota
	RecDefinition
	RecTheorem
	RecInductive
	RecInitNat    // InitNat, first
	RecInitString // InitString
	RecQuot       // AddQuot
)

// Record is a declaration that an environment added: the arguments of the
// Add call, or a built-in, which has none. Replay adds it to another
// environment, which checks it again, so that a record from outside, as
// from a cache, is not trusted.
type Record struct {
	Kind        RecordKind
	Name        Name // for an inductive group, its first type
	LevelParams []string
	Type, Value *Expr
	NumParams   int       // for an inductive group
	Types       []IndType // for an inductive group
}

// Records returns the declarations added so far, in order.
func (env *Env) Records() []Record { return slices.Clone(env.records) }

func (env *Env) record(r Record) { env.records = append(env.records, r) }

// Replay adds a recorded declaration, checking it as its Add method does.
func (env *Env) Replay(r Record) error {
	switch r.Kind {
	case RecAxiom:
		return env.AddAxiom(r.Name, r.LevelParams, r.Type)
	case RecDefinition:
		return env.AddDefinition(r.Name, r.LevelParams, r.Type, r.Value)
	case RecTheorem:
		return env.AddTheorem(r.Name, r.LevelParams, r.Type, r.Value)
	case RecInductive:
		return env.AddInductive(r.LevelParams, r.NumParams, r.Types)
	case RecInitNat:
		return env.InitNat()
	case RecInitString:
		return env.InitString()
	case RecQuot:
		return env.AddQuot()
	}
	return &Error{Decl: r.Name, Msg: "unknown kind of record"}
}

// Truncate removes the declarations of the records from n on, so that the
// environment is as it was before them: for a replay that failed part of
// the way, or a package checked again. Nothing left refers to them, since
// they came last. It keeps them, with their declarations, until the next
// Add: Readd puts them back in order. Those that an earlier Truncate kept
// stay after them, since nothing was added in between but by Readd. It
// panics below a built-in record, which cannot be undone.
func (env *Env) Truncate(n int) {
	var tail []tailRecord
	for _, r := range env.records[n:] {
		if r.Kind >= RecInitNat {
			panic("kernel: Truncate below a built-in record")
		}
		names := []Name{r.Name}
		for _, it := range r.Types {
			names = append(names, it.Name, it.Name.Append("Rec"))
			for _, c := range it.Ctors {
				names = append(names, c.Name)
			}
		}
		t := tailRecord{r: r}
		for _, x := range names {
			if d, ok := env.decls[x]; ok {
				t.decls = append(t.decls, d)
			}
			delete(env.decls, x)
		}
		tail = append(tail, t)
	}
	env.records = env.records[:n]
	env.tail = append(tail, env.tail...)
}

// tailRecord is a record that Truncate removed, with its declarations.
type tailRecord struct {
	r     Record
	decls []*Decl
}

// Next returns the record that Readd would put back, if any.
func (env *Env) Next() (Record, bool) {
	if len(env.tail) == 0 {
		return Record{}, false
	}
	return env.tail[0].r, true
}

// Readd puts back the first record that the last Truncate removed, if it
// equals r, and reports whether it did. Nothing has been added since the
// Truncate but the records put back before it, so the environment is as it
// was when the record was checked, and it is not checked again: the
// elaborator checks a package again this way without the cost of the
// declarations that did not change.
func (env *Env) Readd(r Record) bool {
	if len(env.tail) == 0 || !recordEqual(env.tail[0].r, r) {
		return false
	}
	t := env.tail[0]
	for _, d := range t.decls {
		env.decls[d.name] = d
	}
	env.records = append(env.records, t.r)
	env.tail = env.tail[1:]
	return true
}

// recordEqual reports whether two records add the same declarations.
func recordEqual(a, b Record) bool {
	if a.Kind != b.Kind || a.Name != b.Name || !slices.Equal(a.LevelParams, b.LevelParams) || a.NumParams != b.NumParams ||
		!optEqual(a.Type, b.Type) || !optEqual(a.Value, b.Value) || len(a.Types) != len(b.Types) {
		return false
	}
	for i, x := range a.Types {
		y := b.Types[i]
		if x.Name != y.Name || !exprEqual(x.Type, y.Type) || len(x.Ctors) != len(y.Ctors) {
			return false
		}
		for j, c := range x.Ctors {
			if c.Name != y.Ctors[j].Name || !exprEqual(c.Type, y.Ctors[j].Type) {
				return false
			}
		}
	}
	return true
}

func optEqual(a, b *Expr) bool {
	if a == nil || b == nil {
		return a == b
	}
	return exprEqual(a, b)
}
