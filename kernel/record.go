package kernel

import "slices"

// RecordKind is the kind of a recorded declaration.
type RecordKind uint8

const (
	RecAxiom RecordKind = iota
	RecDefinition
	RecTheorem
	RecInductive
)

// Record is a declaration that an environment added: the arguments of the
// Add call. Replay adds it to another environment, which checks it again,
// so that a record from outside, as from a cache, is not trusted.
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
	}
	return &Error{Decl: r.Name, Msg: "unknown kind of record"}
}
