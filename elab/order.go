package elab

import (
	"maps"
	"slices"
	"strings"

	"goproof/syntax"
)

// group is a strongly connected set of declarations (§6.2).
type group struct {
	decls     []*declInfo // in source order
	recursive bool
}

// order computes the groups of the package's declarations, each after the
// groups it uses. Tarjan's algorithm emits them in that order, and
// visiting in source order keeps it otherwise: a group comes right after
// the groups that its first declaration needs. Instances are visited
// first, so that resolution finds them in the declarations that do not
// precede them by use (§6.8), then @simp theorems, for simp.
func (c *checker) order() []*group {
	core := c.coreObjects()
	for _, d := range c.decls {
		if d.obj != nil {
			d.refs = c.refs(d)
			if isInductive(d.obj) && core != nil && !slices.Contains(core, d.obj) {
				d.refs = append(d.refs, core...)
			}
		}
	}
	var infos []*declInfo
	index := map[*Object]int{}
	for _, d := range c.instanceOrder() {
		index[d.obj] = len(infos)
		infos = append(infos, d)
	}
	// Then @simp theorems, so that simp sees them in the declarations
	// that do not precede them by use (§6.10).
	for _, simp := range []bool{true, false} {
		for _, d := range c.decls {
			if d.obj != nil && d.obj.Kind != ObjInstance && isSimpTheorem(d) == simp {
				index[d.obj] = len(infos)
				infos = append(infos, d)
			}
		}
	}
	n := len(infos)
	edges := make([][]int, n)
	self := make([]bool, n)
	for i, d := range infos {
		for _, obj := range d.refs {
			if j, ok := index[obj]; ok {
				edges[i] = append(edges[i], j)
				self[i] = self[i] || i == j
			}
		}
	}
	comp := tarjan(n, edges)
	ncomp := 0
	for _, k := range comp {
		ncomp = max(ncomp, k+1)
	}
	groups := make([]*group, ncomp)
	for i, k := range comp {
		g := groups[k]
		if g == nil {
			g = &group{}
			groups[k] = g
		}
		g.decls = append(g.decls, infos[i])
		g.recursive = g.recursive || self[i] || len(g.decls) > 1
	}
	return groups
}

func isSimpTheorem(d *declInfo) bool {
	_, ok := d.decl.(*syntax.TheoremDecl)
	return ok && hasAttr(d.decl, "simp")
}

// instanceOrder returns the instances of the package, the roots that
// order visits first: in source order, except that an instance whose
// declarations use the class of another instance comes after it, where
// that makes no cycle. The use may be resolution, as of + in the function
// that an instance names, which the references do not show (§6.8).
func (c *checker) instanceOrder() []*declInfo {
	var insts []*declInfo
	byObj := map[*Object]*declInfo{}
	for _, d := range c.decls {
		if d.obj != nil {
			byObj[d.obj] = d
			if d.obj.Kind == ObjInstance {
				insts = append(insts, d)
			}
		}
	}
	// uses[i]: the classes used by instance i and the declarations of
	// the package it needs, transitively.
	uses := make([]map[*Object]bool, len(insts))
	for i, d := range insts {
		uses[i] = map[*Object]bool{}
		seen := map[*declInfo]bool{}
		var visit func(d *declInfo)
		visit = func(d *declInfo) {
			if seen[d] {
				return
			}
			seen[d] = true
			for _, cl := range d.classes {
				uses[i][cl] = true
			}
			for _, r := range d.refs {
				if rd := byObj[r]; rd != nil && (rd == insts[i] || rd.obj.Kind != ObjInstance) {
					visit(rd)
				}
			}
		}
		visit(d)
	}
	before := make([][]int, len(insts)) // before[i]: instances to visit first
	for i := range insts {
		for j, dj := range insts {
			if cl := c.instanceClass(dj); i != j && cl != nil && uses[i][cl] {
				if cli := c.instanceClass(insts[i]); cli == nil || !uses[j][cli] {
					before[i] = append(before[i], j)
				}
			}
		}
	}
	var out []*declInfo
	done := make([]bool, len(insts))
	onPath := make([]bool, len(insts))
	var emit func(i int)
	emit = func(i int) {
		if done[i] || onPath[i] {
			return
		}
		onPath[i] = true
		for _, j := range before[i] {
			emit(j)
		}
		onPath[i] = false
		done[i] = true
		out = append(out, insts[i])
	}
	for i := range insts {
		emit(i)
	}
	return out
}

// instanceClass returns the class of an instance declaration, or nil.
func (c *checker) instanceClass(d *declInfo) *Object {
	id, ok := d.decl.(*syntax.InstanceDecl)
	if !ok {
		return nil
	}
	x := id.Type
	for {
		switch y := x.(type) {
		case *syntax.Bracket:
			x = y.X
			continue
		case *syntax.Paren:
			x = y.X
			continue
		case *syntax.Name:
			if o := c.lookup(y.Name); o != nil && o.class {
				return o
			}
		}
		return nil
	}
}

// tarjan returns the strongly connected component of each node, numbered
// in the order the components are completed.
func tarjan(n int, edges [][]int) []int {
	comp := make([]int, n)
	low := make([]int, n)
	num := make([]int, n) // 0: unvisited; else visit order + 1
	onStack := make([]bool, n)
	var stack []int
	counter, ncomp := 0, 0
	var visit func(v int)
	visit = func(v int) {
		counter++
		num[v], low[v] = counter, counter
		stack = append(stack, v)
		onStack[v] = true
		for _, w := range edges[v] {
			if num[w] == 0 {
				visit(w)
				low[v] = min(low[v], low[w])
			} else if onStack[w] {
				low[v] = min(low[v], num[w])
			}
		}
		if low[v] == num[v] {
			for {
				w := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[w] = false
				comp[w] = ncomp
				if w == v {
					break
				}
			}
			ncomp++
		}
	}
	for v := range n {
		if num[v] == 0 {
			visit(v)
		}
	}
	return comp
}

// classify checks that a recursive group is one that can be elaborated:
// a group of inductive types and structures, or of functions and
// theorems. It reports other groups at their first declaration, and marks
// them failed.
func (c *checker) classify(g *group) bool {
	if !g.recursive {
		return true
	}
	var types, funcs, others []string
	for _, d := range g.decls {
		switch d.obj.Kind {
		case ObjInductive, ObjStruct:
			types = append(types, d.obj.Name)
		case ObjFunc, ObjTheorem:
			funcs = append(funcs, d.obj.Name)
		default:
			others = append(others, d.obj.Kind.String()+" "+d.obj.Name)
		}
	}
	pos := g.decls[0].obj.Pos
	switch {
	case len(others) > 0:
		c.errorf(pos, "invalid recursion through %s", strings.Join(others, ", "))
	case len(types) > 0 && len(funcs) > 0:
		c.errorf(pos, "cycle mixes types and functions: %s", strings.Join(append(types, funcs...), ", "))
	default:
		return true
	}
	for _, d := range g.decls {
		d.obj.state = stateFailed
	}
	return false
}

// refs returns the package objects and variables that a declaration
// refers to, in its signature and its body.
func (c *checker) refs(di *declInfo) []*Object {
	c.file = di.file
	w := &refWalker{c: c, locals: map[string]int{}, seen: map[*Object]bool{}, vars: map[string]*variable{}, ops: map[string]bool{}}
	defer func() { di.classes = w.classes() }()
	for _, v := range di.vars {
		w.vars[v.id.Name] = v
	}
	if di.obj != nil && di.obj.Kind == ObjVar {
		w.expr(di.obj.Var.typ)
		return w.out
	}
	switch d := di.decl.(type) {
	case *syntax.FuncDecl:
		n := w.recv(d.Recv) + w.sig(d.Sig)
		w.expr(d.Result)
		w.decreasing(d.Decreasing)
		w.block(d.Body)
		w.pop(n)
	case *syntax.TheoremDecl:
		n := w.recv(d.Recv) + w.sig(d.Sig)
		w.expr(d.Statement)
		w.decreasing(d.Decreasing)
		w.tactics(d.Body)
		w.pop(n)
	case *syntax.AxiomDecl:
		n := w.recv(d.Recv) + w.sig(d.Sig)
		w.expr(d.Type)
		w.pop(n)
	case *syntax.TypeDecl:
		n := w.params(d.Params)
		switch s := d.Spec.(type) {
		case *syntax.Alias:
			w.expr(s.Type)
		case *syntax.Inductive:
			n += w.params(s.Indices)
			w.expr(s.Universe)
			for _, ct := range s.Ctors {
				m := w.params(ct.Implicit) + w.params(ct.Fields)
				w.expr(ct.Result)
				w.pop(m)
			}
		case *syntax.Struct:
			w.expr(s.Universe)
			for _, f := range s.Fields {
				switch f := f.(type) {
				case *syntax.NamedField:
					w.expr(f.Type)
					n += w.push(f.Names)
				case *syntax.EmbeddedField:
					w.expr(f.Type)
				}
			}
		case *syntax.Interface:
			w.expr(s.Universe)
			syntax.Inspect(s, w.inspect)
		}
		w.pop(n)
	case *syntax.InstanceDecl:
		n := w.params(d.Params)
		w.expr(d.Type)
		for _, e := range d.Members {
			w.expr(e.Value)
		}
		w.pop(n)
	case *syntax.Directive:
		if d.Arg != nil {
			w.expr(d.Arg)
		}
	}
	return w.out
}

// opClasses are the classes of the prelude behind operators (§5.7).
var opClasses = map[syntax.BinaryOp]string{
	syntax.Add: "Add", syntax.Sub: "Sub", syntax.Mul: "Mul", syntax.Div: "Div", syntax.Mod: "Mod", syntax.Pow: "Pow",
	syntax.Lt: "LT", syntax.Gt: "LT", syntax.Le: "LE", syntax.Ge: "LE",
}

// classes returns the classes that the declaration walked uses: through
// operators, their members, or by name.
func (w *refWalker) classes() []*Object {
	var out []*Object
	seen := map[*Object]bool{}
	add := func(o *Object) {
		if o != nil && o.class && !seen[o] {
			seen[o] = true
			out = append(out, o)
		}
	}
	for _, cl := range slices.Sorted(maps.Keys(w.ops)) {
		add(w.c.universe[cl])
	}
	for _, o := range w.out {
		add(o)
		add(o.Parent)
	}
	return out
}

// refWalker finds references to package objects, skipping local names.
type refWalker struct {
	c      *checker
	locals map[string]int
	scope  []string
	seen   map[*Object]bool
	out    []*Object
	vars   map[string]*variable
	types  map[string][]string // the head type names of locals, innermost last
	ops    map[string]bool     // the classes of the operators used
}

func (w *refWalker) ref(obj *Object) {
	if obj != nil && !w.seen[obj] {
		w.seen[obj] = true
		w.out = append(w.out, obj)
	}
}

// decreasing walks a decreasing clause.
func (w *refWalker) decreasing(d *syntax.Decreasing) {
	if d != nil {
		w.expr(d.Measure)
		if d.Proof != nil {
			w.tactics(d.Proof)
		}
	}
}

// recv walks a receiver, and brings its name into scope.
func (w *refWalker) recv(r *syntax.Receiver) int {
	if r == nil {
		return 0
	}
	w.expr(r.Type)
	return w.pushTyped([]*syntax.Ident{r.Name}, r.Type)
}

// pushTyped is push for names of the type t.
func (w *refWalker) pushTyped(ids []*syntax.Ident, t syntax.Expr) int {
	w.push(ids)
	h := typeHeadName(t)
	for _, id := range ids {
		hs := w.types[id.Name]
		hs[len(hs)-1] = h
	}
	return len(ids)
}

// selector records x.f: a member or method of a type x, or a method of
// the type of a value x (§6.5). The type of x is known when x is a local
// or variable with a written type; otherwise x.f may be any method f.
func (w *refWalker) selector(e *syntax.Select) {
	if n, ok := e.X.(*syntax.Name); ok && w.locals[n.Name] == 0 && w.vars[n.Name] == nil && w.c.pkg.Scope[n.Name] == nil {
		if w.c.importNamed(n.Name) != nil {
			return // checked already, in its package
		}
	}
	if n, ok := e.X.(*syntax.Name); ok && w.locals[n.Name] == 0 && w.vars[n.Name] == nil {
		if t := w.c.typeObject(n.Name); t != nil {
			w.name(n.Name)
			if m := w.c.method(t, e.Sel.Name); m != nil && m.Parent == t && (m.Kind == ObjFunc || m.Kind == ObjTheorem || m.Kind == ObjAxiom) {
				w.ref(m)
			}
			return
		}
		if obj := w.c.pkg.Scope[n.Name]; obj != nil && (obj.Kind == ObjFunc || obj.Kind == ObjTheorem) && isEquationName(e.Sel.Name) {
			w.ref(obj)
			return
		}
	}
	if s, ok := e.X.(*syntax.Select); ok && isEquationName(e.Sel.Name) {
		w.selector(s) // T.f.Eq1 depends on T.f
		return
	}
	w.expr(e.X)
	head := ""
	if n, ok := e.X.(*syntax.Name); ok {
		if hs := w.types[n.Name]; w.locals[n.Name] > 0 && len(hs) > 0 {
			head = hs[len(hs)-1]
		} else if v := w.vars[n.Name]; w.locals[n.Name] == 0 && v != nil && v.typ != nil {
			head = typeHeadName(v.typ)
		}
	}
	if t := w.c.typeObject(head); head != "" && t != nil {
		if m := w.c.method(t, e.Sel.Name); m != nil && (m.Kind == ObjFunc || m.Kind == ObjTheorem || m.Kind == ObjAxiom) {
			w.ref(m)
		}
		return
	}
	for _, m := range w.c.methodsNamed(e.Sel.Name) {
		w.ref(m)
	}
}

func (w *refWalker) name(s string) {
	if w.locals[s] > 0 {
		return
	}
	if w.c.pkg.Scope[s] == nil && w.vars[s] == nil {
		w.c.dotImported(s) // marks the import used
	}
	obj := w.c.pkg.Scope[s]
	if v := w.vars[s]; v != nil {
		obj = v.obj
	}
	w.ref(obj)
}

// push brings names into scope and returns how many.
func (w *refWalker) push(ids []*syntax.Ident) int {
	if w.types == nil {
		w.types = map[string][]string{}
	}
	for _, id := range ids {
		w.locals[id.Name]++
		w.scope = append(w.scope, id.Name)
		w.types[id.Name] = append(w.types[id.Name], "")
	}
	return len(ids)
}

// pop removes the last n names from scope.
func (w *refWalker) pop(n int) {
	for range n {
		s := w.scope[len(w.scope)-1]
		w.scope = w.scope[:len(w.scope)-1]
		w.locals[s]--
		w.types[s] = w.types[s][:len(w.types[s])-1]
	}
}

func (w *refWalker) params(ps []*syntax.ParamDecl) int {
	n := 0
	for _, p := range ps {
		w.expr(p.Type)
		n += w.pushTyped(p.Names, p.Type)
	}
	return n
}

func (w *refWalker) sig(s *syntax.Signature) int {
	return w.params(s.Implicit) + w.params(s.Explicit)
}

func (w *refWalker) block(b *syntax.Block) {
	if b == nil {
		return
	}
	n := 0
	for _, d := range b.Decls {
		switch d := d.(type) {
		case *syntax.Define:
			for _, v := range d.Values {
				w.expr(v)
			}
			n += w.push(d.Names)
		case *syntax.VarDef:
			w.expr(d.Type)
			for _, v := range d.Values {
				w.expr(v)
			}
			n += w.push(d.Names)
		}
	}
	w.expr(b.Value)
	w.pop(n)
}

// tactics walks the expressions of a tactic block. Names bound by tactics
// are not tracked yet (M7).
func (w *refWalker) tactics(b *syntax.TacticBlock) {
	if b != nil {
		syntax.Inspect(b, w.inspect)
	}
}

func (w *refWalker) inspect(n syntax.Node) bool {
	if e, ok := n.(syntax.Expr); ok {
		w.expr(e)
		return false
	}
	return true
}

func (w *refWalker) expr(e syntax.Expr) {
	switch e := e.(type) {
	case nil:
	case *syntax.Name:
		w.name(e.Name)
	case *syntax.Type:
		w.level(e.Level)
	case *syntax.Sort:
		w.level(e.Level)
	case *syntax.Paren:
		w.expr(e.X)
	case *syntax.Select:
		w.selector(e)
	case *syntax.Bracket:
		w.expr(e.X)
		for _, a := range e.Args {
			w.expr(a.Value)
		}
	case *syntax.Call:
		w.expr(e.Fun)
		for _, a := range e.Args {
			w.expr(a)
		}
	case *syntax.CompositeLit:
		w.expr(e.Type)
		for _, el := range e.Elems {
			w.expr(el.Value)
		}
	case *syntax.Unary:
		if e.Op == syntax.Neg {
			w.ops["Neg"] = true
		}
		w.expr(e.X)
	case *syntax.Binary:
		if cl := opClasses[e.Op]; cl != "" {
			w.ops[cl] = true
		}
		w.expr(e.X)
		w.expr(e.Y)
	case *syntax.FuncType:
		n := w.sig(e.Sig)
		w.expr(e.Result)
		w.pop(n)
	case *syntax.Forall:
		n := w.sig(e.Sig)
		w.expr(e.Body)
		w.pop(n)
	case *syntax.Exists:
		if w.c.conf.Universe == nil { // in the prelude, exists needs Exists
			w.ref(w.c.pkg.Scope["Exists"])
		}
		n := w.params(e.Params)
		w.expr(e.Body)
		w.pop(n)
	case *syntax.FuncLit:
		n := w.sig(e.Sig)
		w.expr(e.Result)
		w.block(e.Body)
		w.pop(n)
	case *syntax.If:
		w.expr(e.Cond)
		n := 0
		if e.Name != nil {
			n = w.push([]*syntax.Ident{e.Name})
		}
		w.block(e.Then)
		w.pop(n)
		switch el := e.Else.(type) {
		case *syntax.ElseIf:
			w.expr(el.If)
		case *syntax.ElseBlock:
			w.block(el.Block)
		}
	case *syntax.Switch:
		for _, s := range e.Scrutinees {
			w.expr(s)
		}
		for _, cl := range e.Clauses {
			switch cl := cl.(type) {
			case *syntax.SwitchCase:
				var vars []*syntax.Ident
				for _, row := range cl.Alts {
					for _, p := range row.Patterns {
						vars = w.pattern(p, vars)
					}
				}
				n := w.push(vars)
				w.block(cl.Body)
				w.pop(n)
			case *syntax.SwitchDefault:
				w.block(cl.Body)
			}
		}
	case *syntax.ProofExpr:
		w.tactics(e.Block)
	}
}

// pattern records the references of a pattern, and appends the variables
// it binds: an unqualified name without arguments is taken as a variable.
func (w *refWalker) pattern(p syntax.Pattern, vars []*syntax.Ident) []*syntax.Ident {
	switch p := p.(type) {
	case *syntax.NamePat:
		if len(p.Name.Parts) == 1 && p.Implicit == nil && p.Args == nil {
			return append(vars, p.Name.Parts[0])
		}
		if len(p.Name.Parts) > 1 {
			w.name(p.Name.Parts[0].Name)
		}
		for _, a := range p.Implicit {
			vars = w.pattern(a.Pattern, vars)
		}
		for _, a := range p.Args {
			vars = w.pattern(a, vars)
		}
	case *syntax.AnonPat:
		for _, a := range p.Elems {
			vars = w.pattern(a, vars)
		}
	case *syntax.AddPat:
		vars = w.pattern(p.Base, vars)
	case *syntax.ParenPat:
		vars = w.pattern(p.X, vars)
	}
	return vars
}

// level records the level variables of a level.
func (w *refWalker) level(l syntax.Level) {
	switch l := l.(type) {
	case *syntax.LevelParam:
		w.name(l.Name)
	case *syntax.LevelAdd:
		w.level(l.Base)
	case *syntax.LevelMax:
		w.level(l.X)
		w.level(l.Y)
	case *syntax.LevelIMax:
		w.level(l.X)
		w.level(l.Y)
	case *syntax.LevelParen:
		w.level(l.X)
	}
}

// coreObjects returns, in the prelude, the types that derived constants
// need (derived.go). Every other inductive type of the prelude comes after
// them, so that its derived constants exist when it does.
func (c *checker) coreObjects() []*Object {
	if c.conf.Universe != nil {
		return nil
	}
	var objs []*Object
	for _, n := range coreNames {
		if obj := c.pkg.Scope[n]; obj != nil {
			objs = append(objs, obj)
		}
	}
	return objs
}
