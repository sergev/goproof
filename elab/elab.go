// Package elab is the elaborator: it translates the AST of a package into
// core terms, and adds them to the kernel environment (spec §8.5). It is
// not trusted: the kernel checks everything it adds.
package elab

import (
	"io"
	"maps"
	"time"

	"goproof/diag"
	"goproof/kernel"
	"goproof/syntax"
)

// Config configures the check of a package.
type Config struct {
	// Path is the import path of the package, used in kernel names
	// (§8.9). Until M9, it defaults to the package name.
	Path string
	// Universe is the package whose names every package sees (§6.13):
	// the prelude. It is nil when checking the prelude itself.
	Universe *Package
	// Out receives the output of directives, or nil.
	Out io.Writer
	// Imports holds the checked packages that the package imports, by
	// import path.
	Imports map[string]*Package
	// Interrupt, if set, is called in the elaborator's long loops and
	// when an error is reported; an error from it stops the check of the
	// package, with one error. It should be the function given to the
	// kernel's Env.SetInterrupt, and keep failing once it has failed.
	Interrupt func() error
	// Begin, if set, is called as each group of declarations and each
	// directive starts: a time limit per declaration restarts its clock.
	Begin func()
	// Checked, if set, is called after each group of declarations is
	// checked: an editor shows the results so far.
	Checked func()
	// Time, if set, receives the time taken by each group of
	// declarations, named by its first, and by each directive.
	Time func(pos syntax.Pos, name string, d time.Duration)
	// Verbose makes the failures of auto, simp, and omega show what they
	// tried (§7.8).
	Verbose bool
	// Prev, if set, is the previous check of the package, whose records
	// the last Truncate of the environment removed: the declarations that
	// did not change are put back instead of being checked again
	// (doc/Editor.md §5).
	Prev *Package
	// Info, if set, collects the proof states at the tactics, for an
	// editor (doc/Editor.md §7). The package keeps it.
	Info *Info

	builtins []kernel.Name // kernel declarations in the package block
}

// Package is a checked package.
type Package struct {
	Name  string
	Path  string
	Scope map[string]*Object // the package block

	// Methods are the methods declared in the package, by receiver type.
	Methods map[*Object]map[string]*Object

	// Nested maps each auxiliary type of a nested inductive type, of this
	// package or the ones it uses, to the occurrence it stands for, as a
	// function of the group's parameters (§6.7.2).
	Nested map[kernel.Name]*kernel.Expr

	// Instances are the declared instances of the package (§6.8).
	Instances []*Instance
	// Simps are the @simp theorems of the package (§6.10).
	Simps []kernel.Name
	// Autos are the hints of auto: the @auto theorems of the package, and
	// the constructors of its @auto inductive types (§6.10).
	Autos []kernel.Name
	// Forwards are the rules of saturate: the @forward theorems and
	// axioms of the package (§6.10).
	Forwards []kernel.Name
	// Readded counts the declarations put back from Config.Prev.
	Readded int
	// Interrupted is set if Config.Interrupt stopped the check: the
	// package has the declarations checked until then.
	Interrupted bool
	// Info is Config.Info.
	Info *Info

	proofs map[kernel.Name]string // proofKey of the theorems proved without diagnostics

	imports  []*Package // the packages it imports
	universe *Package
	fset     *syntax.FileSet
	printer  *Printer
}

// checker checks one package.
type checker struct {
	fset     *syntax.FileSet
	files    []*syntax.SourceFile
	env      *kernel.Env
	conf     *Config
	diags    *diag.List
	pkg      *Package
	decls    []*declInfo // in source order
	printer  Printer
	universe map[string]*Object

	// groupLocals holds the types of the inductive group being
	// elaborated, as free variables.
	groupLocals map[*Object]*kernel.Expr

	later []func() // collection steps that need all declarations
	// auxPending are the auxiliary types that receivers name before their
	// groups are checked (§6.7.2), by kernel name.
	auxPending map[kernel.Name]*Object
	specific   map[[2]*Object]bool // moreSpecific, cached

	// recOccs are the uses of the members of the recursive group being
	// elaborated (structural.go).
	recOccs map[uint64]recOcc

	// pendingDerived are inductive groups whose derived constants wait
	// for the prelude types they need.
	pendingDerived [][]*Object

	// The imports of each file, and the file of the declaration being
	// collected, ordered, or elaborated.
	fileScopes map[*syntax.SourceFile]*fileScope
	file       *syntax.SourceFile

	// active is the position of the innermost tactic, directive, or
	// declaration being checked, where an interruption is reported.
	active syntax.Pos

	// reusing is set while the declarations are those of Config.Prev
	// (reuse.go).
	reusing bool
}

// declInfo is a top-level declaration to elaborate.
type declInfo struct {
	decl syntax.Decl
	file *syntax.SourceFile
	obj  *Object     // nil for directives
	refs []*Object   // the package objects it refers to
	vars []*variable // the variables in scope
	// classes are the classes it uses, by operators, members, or names:
	// it is checked after the package's instances of them, if it can be.
	classes []*Object
}

// Check elaborates the files of one package, in order of their names, and
// adds their declarations to env. It reports problems to diags.
func Check(fset *syntax.FileSet, files []*syntax.SourceFile, env *kernel.Env, conf *Config, diags *diag.List) (pkg *Package) {
	c := &checker{fset: fset, files: files, env: env, conf: conf, diags: diags}
	c.pkg = &Package{Scope: map[string]*Object{}, Nested: map[kernel.Name]*kernel.Expr{}, proofs: map[kernel.Name]string{}, Info: conf.Info}
	if conf.Prev != nil {
		_, c.reusing = env.Next()
	}
	if conf.Universe != nil {
		c.pkg.universe = conf.Universe
		c.universe = conf.Universe.Scope
		maps.Copy(c.pkg.Nested, conf.Universe.Nested)
	}
	for _, p := range conf.Imports {
		if p != nil {
			maps.Copy(c.pkg.Nested, p.Nested)
			c.pkg.imports = append(c.pkg.imports, p)
		}
	}
	if !c.packageClause() {
		return c.pkg
	}
	c.printer = Printer{Env: env, Pkg: c.pkg.Path, Nested: c.pkg.Nested}
	c.pkg.fset, c.pkg.printer = fset, &c.printer
	for _, n := range conf.builtins {
		if obj := declareKernel(env, c.pkg.Scope, n); obj != nil && obj.Kind == ObjInductive {
			c.pendingDerived = append(c.pendingDerived, []*Object{obj})
		}
	}
	defer func() { pkg = c.pkg }() // also when interrupted
	defer c.stopped()
	c.collect()
	c.checkImports()
	c.lookalikes()
	for _, g := range c.order() {
		c.checkGroup(g)
		if conf.Checked != nil {
			conf.Checked()
		}
	}
	c.checkOverlaps()
	c.directives()
	c.unusedImports()
	return c.pkg
}

// checkGroup elaborates a group of declarations. A group that uses a
// failed declaration is skipped: its problem has been reported.
func (c *checker) checkGroup(g *group) {
	for _, d := range g.decls {
		failed := d.obj.state == stateFailed
		for _, r := range d.refs {
			failed = failed || r.state == stateFailed
		}
		if failed {
			for _, d := range g.decls {
				d.obj.state = stateFailed
			}
			return
		}
	}
	if !c.classify(g) {
		return
	}
	defer c.at(g.decls[0].decl.Pos())()
	defer c.timed(g.decls[0].decl.Pos(), g.decls[0].obj.Name)()
	c.elabGroup(g)
	c.registerSimps(g)
	c.registerAutos(g)
	c.registerForwards(g)
}

// errorf reports an error. If the check was interrupted, the error may
// follow from the interruption, so the interruption is reported instead.
func (c *checker) errorf(pos syntax.Pos, format string, args ...any) *diag.Diagnostic {
	c.poll()
	return c.diags.Errorf(pos, format, args...)
}

func (c *checker) warningf(pos syntax.Pos, format string, args ...any) *diag.Diagnostic {
	return c.diags.Warningf(pos, format, args...)
}

// unsupported reports a feature of a later milestone.
func (c *checker) unsupported(pos syntax.Pos, what, milestone string) {
	c.errorf(pos, "%s not supported yet (%s)", what, milestone)
}

// packageClause checks that all files belong to one package, and sets
// its name and path.
func (c *checker) packageClause() bool {
	if len(c.files) == 0 {
		return false
	}
	name := c.files[0].Name.Name
	ok := true
	for _, f := range c.files[1:] {
		if f.Name.Name != name {
			c.errorf(f.Name.Pos(), "package %s; expected package %s", f.Name.Name, name)
			ok = false
		}
	}
	c.pkg.Name = name
	c.pkg.Path = c.conf.Path
	if c.pkg.Path == "" {
		c.pkg.Path = name
	}
	return ok
}

// object returns the object of a kernel name of the package or the
// prelude, or nil.
func (c *checker) object(n kernel.Name) *Object {
	pkg := c.objectPkg(n)
	if pkg == nil {
		return nil
	}
	scope := pkg.Scope
	parts := n.Parts()
	obj := scope[parts[0]]
	for _, p := range parts[1:] {
		if obj == nil {
			break
		}
		obj = obj.Members[p]
	}
	if obj == nil && len(parts) > 1 {
		// A method, declared on a type possibly of another package.
		for _, ms := range pkg.Methods {
			if m := ms[parts[len(parts)-1]]; m != nil && m.KName == n {
				return m
			}
		}
	}
	return obj
}

// lookup resolves a name in the package block, the names that the
// current file imports with ".", then the universe block (§5.1).
func (c *checker) lookup(name string) *Object {
	if obj := c.pkg.Scope[name]; obj != nil {
		return obj
	}
	if obj := c.dotImported(name); obj != nil {
		return obj
	}
	return c.universe[name]
}
