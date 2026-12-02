package elab

import (
	"unicode"
	"unicode/utf8"

	"goproof/kernel"
	"goproof/syntax"
)

// Imports (§6.1). An import declares a name in its file's scope: the
// imported package's name, an alias, or with ".", the package's exported
// names themselves.

// importSpec is an import of a file.
type importSpec struct {
	spec *syntax.ImportSpec
	pkg  *Package
	name string // "" for a dot import
	used bool
}

// fileScope is the scope of a file: its imports.
type fileScope struct {
	imports []*importSpec
	byName  map[string]*importSpec
}

// isExported reports whether name is exported (§6.3).
func isExported(name string) bool {
	r, _ := utf8.DecodeRuneInString(name)
	return unicode.Is(unicode.Lu, r) || unicode.Is(unicode.Lt, r)
}

// collectImports declares the imports of the file f.
func (c *checker) collectImports(f *syntax.SourceFile) {
	fs := &fileScope{byName: map[string]*importSpec{}}
	if c.fileScopes == nil {
		c.fileScopes = map[*syntax.SourceFile]*fileScope{}
	}
	c.fileScopes[f] = fs
	for _, d := range f.Imports {
		for _, s := range d.Specs {
			pkg := c.conf.Imports[s.Path]
			if pkg == nil {
				c.errorf(s.PathPos, "package %q is not loaded", s.Path)
				continue
			}
			is := &importSpec{spec: s, pkg: pkg, name: pkg.Name}
			switch n := s.Name.(type) {
			case *syntax.DotImport:
				is.name = ""
			case *syntax.NamedImport:
				if n.Name.Name == "_" {
					continue // for its instances only (§6.8), which are candidates
				}
				is.name = n.Name.Name
			}
			if is.name != "" {
				if prev := fs.byName[is.name]; prev != nil {
					c.errorf(s.Pos(), "%s redeclared in this file", is.name).Notef(prev.spec.Pos(), "other import of %s", is.name)
					continue
				}
				fs.byName[is.name] = is
			}
			fs.imports = append(fs.imports, is)
		}
	}
}

// checkImports reports conflicts between imports and the package block,
// once it is collected.
func (c *checker) checkImports() {
	for _, f := range c.files {
		fs := c.fileScopes[f]
		for _, is := range fs.imports {
			if is.name != "" {
				if obj := c.pkg.Scope[is.name]; obj != nil {
					c.errorf(obj.Pos, "%s redeclared in this package", is.name).Notef(is.spec.Pos(), "imported here")
				}
				continue
			}
			for name, obj := range is.pkg.Scope {
				if isExported(name) && c.pkg.Scope[name] != nil {
					c.errorf(c.pkg.Scope[name].Pos, "%s redeclared in this package", name).Notef(is.spec.Pos(), "imported here, by %s", obj.Name)
				}
			}
		}
	}
}

// unusedImports reports the imports that are not used.
func (c *checker) unusedImports() {
	for _, f := range c.files {
		for _, is := range c.fileScopes[f].imports {
			if !is.used {
				c.errorf(is.spec.PathPos, "%q imported and not used", is.spec.Path)
			}
		}
	}
}

// importNamed returns the package imported under name in the current
// file, and marks the import used.
func (c *checker) importNamed(name string) *Package {
	fs := c.fileScopes[c.file]
	if fs == nil {
		return nil
	}
	is := fs.byName[name]
	if is == nil {
		return nil
	}
	is.used = true
	return is.pkg
}

// dotImported returns an exported name of the packages that the current
// file imports with ".", or nil.
func (c *checker) dotImported(name string) *Object {
	fs := c.fileScopes[c.file]
	if fs == nil || !isExported(name) {
		return nil
	}
	for _, is := range fs.imports {
		if is.name == "" {
			if obj := is.pkg.Scope[name]; obj != nil {
				is.used = true
				return obj
			}
		}
	}
	return nil
}

// qualified resolves pkg.Name, where pkg names an import of the current
// file. It reports an unexported or undefined name.
func (c *checker) qualified(pkgName *syntax.Name, sel *syntax.Ident) (*Object, bool) {
	pkg := c.importNamed(pkgName.Name)
	if pkg == nil {
		return nil, false
	}
	obj := pkg.Scope[sel.Name]
	switch {
	case obj == nil:
		c.errorf(sel.Pos(), "undefined: %s.%s", pkgName.Name, sel.Name)
		panic(bailout{})
	case !isExported(sel.Name):
		c.errorf(sel.Pos(), "cannot refer to unexported name %s.%s", pkgName.Name, sel.Name)
		panic(bailout{})
	}
	return obj, true
}

// visible reports whether obj, a member of a namespace, may be named from
// the current package: it belongs to it or to the prelude, or it is
// exported (§6.3).
func (c *checker) visible(obj *Object) bool {
	p := obj.KName.Pkg()
	return p == c.pkg.Path || p == preludePath || isExported(obj.Name)
}

// isImportName reports whether name, not shadowed by a local, names an
// import of the current file.
func (e *elab) isImportName(x syntax.Expr) (*syntax.Name, bool) {
	n, ok := x.(*syntax.Name)
	if !ok || e.local(n.Name) != nil || e.c.pkg.Scope[n.Name] != nil {
		return nil, false
	}
	fs := e.c.fileScopes[e.c.file]
	if fs == nil || fs.byName[n.Name] == nil {
		return nil, false
	}
	return n, true
}

// kernelPkg returns the package of a kernel name, among the current
// package, its imports, and the prelude.
func (c *checker) objectPkg(n kernel.Name) *Package {
	switch n.Pkg() {
	case c.pkg.Path:
		// The prelude's second pass (LoadPrelude) sees the first one.
		if c.conf.Universe != nil && c.pkg.Path == preludePath && c.pkg.Scope[n.Parts()[0]] == nil {
			return c.conf.Universe
		}
		return c.pkg
	case preludePath:
		return c.conf.Universe
	}
	return c.conf.Imports[n.Pkg()]
}

// qualifiedMethod resolves pkg.T.f, the method f declared on the type T
// by the imported package pkg, as in nat.Nat.AddComm (§6.5), or returns
// nil if x is not of that form.
func (e *elab) qualifiedMethod(x *syntax.Select) *Object {
	s, ok := x.X.(*syntax.Select)
	if !ok {
		return nil
	}
	n, ok := e.isImportName(s.X)
	if !ok {
		return nil
	}
	pkg := e.c.importNamed(n.Name)
	t := pkg.Scope[s.Sel.Name]
	if t == nil || !isInductive(t) {
		t = e.c.typeObject(s.Sel.Name) // a type of another package, as Nat
	}
	if t == nil {
		return nil
	}
	m := pkg.Methods[t][x.Sel.Name]
	if m == nil {
		if pkg.Scope[s.Sel.Name] == nil {
			e.fail(x.Sel.Pos(), "undefined: %s.%s.%s", n.Name, s.Sel.Name, x.Sel.Name)
		}
		return nil
	}
	if !isExported(x.Sel.Name) {
		e.fail(x.Sel.Pos(), "cannot refer to unexported name %s.%s.%s", n.Name, s.Sel.Name, x.Sel.Name)
	}
	return m
}

// markUsed marks the current file's imports of pkg used, as when it
// uses a method that pkg declares (§6.5).
func (c *checker) markUsed(pkg *Package) {
	if fs := c.fileScopes[c.file]; fs != nil {
		for _, is := range fs.imports {
			if is.pkg == pkg {
				is.used = true
			}
		}
	}
}
