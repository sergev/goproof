package elab

import (
	"slices"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

// Info collects what the elaborator found at spans of the source, for an
// editor (doc/Editor.md §7). Config.Info asks for it; the package keeps it.
type Info struct {
	// Tactics are the tactics run, and the tactic blocks of proofs, each
	// after those inside it.
	Tactics []TacticInfo
	// Terms are the names and other expressions elaborated, each after
	// those inside it.
	Terms []TermInfo
	// decls are the spans of the theorems whose tactics are recorded, for
	// a later check that takes their proofs over (reuse.go).
	decls map[kernel.Name]syntax.Span
}

// TermInfo is a name or another expression, with its type. A name that
// denotes an object of a package, of the prelude, or a variable has Obj;
// one that denotes a local has Local.
type TermInfo struct {
	syntax.Span
	Obj     *Object
	Local   string
	Package string // the import path of a package name
	e       *elab
	ty      *kernel.Expr
}

// Type prints the type of the term, with the metavariables of its
// declaration as they ended. It reads the environment, so it must not run
// while the environment changes.
func (t *TermInfo) Type() string {
	if t.e == nil || t.ty == nil {
		return ""
	}
	return t.e.str(t.e.instantiate(t.ty))
}

// recordPackage records the name of an imported package.
func (e *elab) recordPackage(n *syntax.Name) {
	if info := e.c.conf.Info; info != nil {
		if pkg := e.c.importNamed(n.Name); pkg != nil {
			info.Terms = append(info.Terms, TermInfo{Span: syntax.Span{From: n.Pos(), To: n.End()}, Package: pkg.Path})
		}
	}
}

// recordNamespace records the type that x names, as List in List.Cons,
// or list.Perm in list.Perm.Trans.
func (e *elab) recordNamespace(x syntax.Expr) {
	if e.c.conf.Info == nil {
		return
	}
	obj := e.namespace(x)
	if obj == nil {
		return
	}
	span := syntax.Span{From: x.Pos(), To: x.End()}
	if s, ok := x.(*syntax.Select); ok {
		span = syntax.Span{From: s.Sel.Pos(), To: s.Sel.End()}
		if n, ok := e.isImportName(s.X); ok {
			e.recordPackage(n)
		}
	}
	var ty *kernel.Expr
	if d, ok := e.c.env.Lookup(obj.KName); ok {
		ty = d.Type()
	}
	e.recordTerm(span, obj, "", ty)
}

// recordObject records a name of an object that a tactic lists, as in
// simp and unfold, at its last identifier.
func (e *elab) recordObject(x syntax.Node, obj *Object) {
	if e.c.conf.Info == nil {
		return
	}
	span := syntax.Span{From: x.Pos(), To: x.End()}
	if s, ok := x.(*syntax.Select); ok {
		span = syntax.Span{From: s.Sel.Pos(), To: s.Sel.End()}
	}
	if d, ok := e.c.env.Lookup(obj.KName); ok {
		e.recordTerm(span, obj, "", d.Type())
	}
}

// recordTerm records an expression and its type, if Config.Info is set.
func (e *elab) recordTerm(span syntax.Span, obj *Object, local string, ty *kernel.Expr) {
	if info := e.c.conf.Info; info != nil && span.From.IsValid() && ty != nil {
		info.Terms = append(info.Terms, TermInfo{Span: span, Obj: obj, Local: local, e: e, ty: ty})
	}
}

// TacticInfo is a tactic or a tactic block, with the goals before and
// after it, as tactic errors print them (§7.1). A tactic that failed, or
// reported an error, is marked; one that stopped has no goals after it.
type TacticInfo struct {
	syntax.Span
	Before, After []string
	Failed        bool
}

// goalStrings prints goals for Info.
func (e *elab) goalStrings(goals []*goal) []string {
	out := make([]string, len(goals))
	for i, g := range goals {
		out[i] = e.goalString(g)
	}
	return out
}

// recordTactic records a tactic run on st, if Config.Info is set, and
// returns a function to call when it is done, with the state after it,
// or nil if it failed.
func (e *elab) recordTactic(span syntax.Span, st *proofState) func(after *proofState) {
	info := e.c.conf.Info
	if info == nil || !span.From.IsValid() {
		return func(*proofState) {}
	}
	before := e.goalStrings(st.goals)
	n := e.c.diags.Len()
	return func(after *proofState) {
		ti := TacticInfo{Span: span, Before: before}
		if after == nil {
			ti.Failed = true
		} else {
			ti.After = e.goalStrings(after.goals)
			// An error in a term of the tactic, from which elaboration
			// went on.
			ti.Failed = slices.ContainsFunc(e.c.diags.Since(n), func(d *diag.Diagnostic) bool { return d.Severity == diag.Error })
		}
		info.Tactics = append(info.Tactics, ti)
	}
}

// recordProof notes the span of a theorem whose tactics were recorded.
func (c *checker) recordProof(di *declInfo) {
	if info := c.conf.Info; info != nil {
		if info.decls == nil {
			info.decls = map[kernel.Name]syntax.Span{}
		}
		info.decls[di.obj.KName] = syntax.Span{From: di.decl.Pos(), To: di.decl.End()}
	}
}

// reuseInfo records the tactics and terms of a theorem whose proof was taken over
// from the previous check, from its records there, moved to the new
// position of the theorem, whose text is the same.
func (c *checker) reuseInfo(di *declInfo) {
	info, prev := c.conf.Info, c.conf.Prev
	if info == nil || prev == nil || prev.Info == nil {
		return
	}
	old, ok := prev.Info.decls[di.obj.KName]
	if !ok {
		return
	}
	delta := di.decl.Pos() - old.From
	for _, ti := range prev.Info.Tactics {
		if ti.From >= old.From && ti.To <= old.To {
			ti.From += delta
			ti.To += delta
			info.Tactics = append(info.Tactics, ti)
		}
	}
	for _, ti := range prev.Info.Terms {
		if ti.From >= old.From && ti.To <= old.To {
			ti.From += delta
			ti.To += delta
			info.Terms = append(info.Terms, ti)
		}
	}
	c.recordProof(di)
}

// runRecorded runs tactics on st, recorded as one tactic over span: a
// proof's block, or the clause of a case.
func (e *elab) runRecorded(span syntax.Span, st *proofState, ts []syntax.Tactic) {
	if e.c.conf.Info == nil {
		e.tactics(st, ts)
		return
	}
	done := e.recordTactic(span, st)
	defer func() {
		if r := recover(); r != nil {
			done(nil)
			panic(r)
		}
	}()
	e.tactics(st, ts)
	done(st)
}

// binding returns the binding of the local v in scope, or nil.
func (e *elab) binding(v *kernel.Expr) *binding {
	for i := len(e.scope) - 1; i >= 0; i-- {
		if e.scope[i].fvar == v {
			return &e.scope[i]
		}
	}
	return nil
}

// fieldObject returns the field that the projection p selects, or nil.
func (e *elab) fieldObject(p *kernel.Expr, name string) *Object {
	if p.Kind() != kernel.KProj {
		return nil
	}
	if t := e.c.object(p.ConstName()); t != nil {
		if f := t.Members[name]; f != nil && f.Kind == ObjField {
			return f
		}
	}
	return nil
}

// Members returns what may follow the term and a dot: for a name of a
// type, its members and methods; for a value, the fields and methods of
// its type. Like Type, it reads the environment.
func (t *TermInfo) Members() []*Object {
	if t.e == nil {
		return nil
	}
	if t.Obj != nil && (isInductive(t.Obj) || t.Obj.Kind == ObjInterface) {
		return t.e.c.pkg.Members(t.Obj, false)
	}
	if t.ty == nil {
		return nil
	}
	r, err := t.e.tc.WHNF(t.e.instantiate(t.ty))
	if err != nil {
		return nil
	}
	f, _ := kernel.AppArgs(r)
	if f.Kind() != kernel.KConst {
		return nil
	}
	if typ := t.e.c.object(f.ConstName()); typ != nil {
		return t.e.c.pkg.Members(typ, true)
	}
	return nil
}

// Members returns the members of the type typ that the package sees: its
// fields if value is set, else its constructors and other members, and
// the methods that the package, the prelude, and its imports declare on
// it.
func (p *Package) Members(typ *Object, value bool) []*Object {
	var out []*Object
	for _, m := range typ.Members {
		if value == (m.Kind == ObjField) {
			out = append(out, m)
		}
	}
	for _, q := range append([]*Package{p, p.universe}, p.imports...) {
		if q == nil {
			continue
		}
		for _, m := range q.Methods[typ] {
			out = append(out, m)
		}
	}
	return out
}

// TypeOf prints the type of an object of the package, the prelude, or an
// import, or returns "" for a field. Like TermInfo.Type, it reads the
// environment.
func (p *Package) TypeOf(o *Object) string {
	if p.printer == nil || o.Kind == ObjField || o.Kind == ObjVar {
		return ""
	}
	d, ok := p.printer.Env.Lookup(o.KName)
	if !ok {
		return ""
	}
	return p.printer.String(d.Type())
}
