package elab

import (
	"maps"
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// A View is the elaborator's knowledge of a checked package, beyond its
// kernel declarations: its names, namespaces, and methods. The cache
// stores it, so that importers can use the package without elaborating
// it again (spec §6.1).
type View struct {
	Name, Path string
	Scope      []ObjectView
	Methods    []MethodsView
	Nested     []NestedView
	Instances  []InstanceView
	Simps      []kernel.Name // the @simp theorems
	Autos      []kernel.Name // the hints of auto
	Forwards   []kernel.Name // the rules of saturate
}

// InstanceView is a declared instance (§6.8).
type InstanceView struct {
	Name, Class kernel.Name
	Priority    int
}

// ObjectView is an object, with its namespace.
type ObjectView struct {
	Kind         ObjKind
	Name         string
	KName        kernel.Name
	Index        int
	Failed       bool
	Recursive    bool
	NoUnfold     bool
	Members      []ObjectView
	Parents      []ParentView // of a structure
	Class        bool
	ClassMembers []string // the own members of a class, in order
	File         string   // where it is declared: the file's name, or ""
	Offset       int      // and the offset of its name in it
}

// ParentView is a parent of a structure, by embedding (§6.7.3).
type ParentView struct {
	Name   string
	Type   kernel.Name
	Stored bool
}

// MethodsView holds the methods of the package on one type.
type MethodsView struct {
	Type    kernel.Name
	Methods []ObjectView
}

// NestedView is an auxiliary type of a nested inductive type (§6.7.2).
type NestedView struct {
	Name kernel.Name
	Occ  *kernel.Expr
}

// View returns the view of pkg.
func (pkg *Package) View() View {
	v := View{Name: pkg.Name, Path: pkg.Path}
	for _, n := range slices.Sorted(maps.Keys(pkg.Scope)) {
		v.Scope = append(v.Scope, objectView(pkg.fset, pkg.Scope[n]))
	}
	types := slices.SortedFunc(maps.Keys(pkg.Methods), func(a, b *Object) int {
		return compareStrings(a.KName.String(), b.KName.String())
	})
	for _, t := range types {
		mv := MethodsView{Type: t.KName}
		for _, n := range slices.Sorted(maps.Keys(pkg.Methods[t])) {
			mv.Methods = append(mv.Methods, objectView(pkg.fset, pkg.Methods[t][n]))
		}
		v.Methods = append(v.Methods, mv)
	}
	for _, in := range pkg.Instances {
		v.Instances = append(v.Instances, InstanceView{in.Obj.KName, in.Class, in.Priority})
	}
	v.Simps = slices.Clone(pkg.Simps)
	v.Autos = slices.Clone(pkg.Autos)
	v.Forwards = slices.Clone(pkg.Forwards)
	for _, n := range slices.SortedFunc(maps.Keys(pkg.Nested), func(a, b kernel.Name) int {
		return compareStrings(a.String(), b.String())
	}) {
		if n.Pkg() == pkg.Path {
			v.Nested = append(v.Nested, NestedView{n, pkg.Nested[n]})
		}
	}
	return v
}

func compareStrings(a, b string) int {
	switch {
	case a < b:
		return -1
	case a > b:
		return 1
	}
	return 0
}

func objectView(fset *syntax.FileSet, o *Object) ObjectView {
	v := ObjectView{Kind: o.Kind, Name: o.Name, KName: o.KName, Index: o.Index,
		Failed: o.state == stateFailed, Recursive: o.recursive, NoUnfold: o.noUnfold}
	v.File, v.Offset, _ = o.Location(fset)
	for _, n := range slices.Sorted(maps.Keys(o.Members)) {
		v.Members = append(v.Members, objectView(fset, o.Members[n]))
	}
	for _, p := range o.parents {
		v.Parents = append(v.Parents, ParentView{p.Name, p.Type, p.Stored})
	}
	v.Class = o.class
	for _, m := range o.memberObjs {
		v.ClassMembers = append(v.ClassMembers, m.Name)
	}
	return v
}

// Restore rebuilds a package from its view. The types on which it declares
// methods are found among its own objects, the universe's, and those of
// imports. Its kernel declarations must be in the environment already.
func Restore(v View, universe *Package, imports []*Package) (*Package, bool) {
	pkg := &Package{Name: v.Name, Path: v.Path, Scope: map[string]*Object{}, Nested: map[kernel.Name]*kernel.Expr{}, imports: imports}
	for _, ov := range v.Scope {
		pkg.Scope[ov.Name] = restoreObject(ov, nil)
	}
	for _, nv := range v.Nested {
		pkg.Nested[nv.Name] = nv.Occ
	}
	pkg.Simps = slices.Clone(v.Simps)
	pkg.Autos = slices.Clone(v.Autos)
	pkg.Forwards = slices.Clone(v.Forwards)
	for _, iv := range v.Instances {
		obj := findObject([]*Package{pkg}, iv.Name)
		if obj == nil {
			return nil, false
		}
		pkg.Instances = append(pkg.Instances, &Instance{Obj: obj, Class: iv.Class, Priority: iv.Priority})
	}
	pkgs := append([]*Package{pkg, universe}, imports...)
	for _, mv := range v.Methods {
		t := findObject(pkgs, mv.Type)
		if t == nil {
			return nil, false
		}
		if pkg.Methods == nil {
			pkg.Methods = map[*Object]map[string]*Object{}
		}
		ms := map[string]*Object{}
		for _, ov := range mv.Methods {
			ms[ov.Name] = restoreObject(ov, t)
		}
		pkg.Methods[t] = ms
	}
	return pkg, true
}

func restoreObject(v ObjectView, parent *Object) *Object {
	o := &Object{Kind: v.Kind, Name: v.Name, KName: v.KName, Pos: syntax.NoPos, Parent: parent, Index: v.Index,
		state: stateDone, recursive: v.Recursive, noUnfold: v.NoUnfold}
	if v.File != "" {
		o.loc = &location{v.File, v.Offset}
	}
	if v.Failed {
		o.state = stateFailed
	}
	for _, p := range v.Parents {
		o.parents = append(o.parents, parentInfo{p.Name, p.Type, p.Stored})
	}
	for _, m := range v.Members {
		if o.Members == nil {
			o.Members = map[string]*Object{}
		}
		o.Members[m.Name] = restoreObject(m, o)
	}
	o.class = v.Class
	for _, n := range v.ClassMembers {
		if m := o.Members[n]; m != nil {
			o.memberObjs = append(o.memberObjs, m)
		}
	}
	return o
}

// findObject returns the object of a kernel name among the packages.
func findObject(pkgs []*Package, n kernel.Name) *Object {
	for _, p := range pkgs {
		if p == nil || p.Path != n.Pkg() {
			continue
		}
		parts := n.Parts()
		obj := p.Scope[parts[0]]
		for _, q := range parts[1:] {
			if obj == nil {
				break
			}
			obj = obj.Members[q]
		}
		if obj != nil {
			return obj
		}
	}
	return nil
}

// location is where a restored object is declared.
type location struct {
	file   string
	offset int
}

// Location returns the name of the file where the object is declared, and
// the offset of its name in it, if known.
func (o *Object) Location(fset *syntax.FileSet) (file string, offset int, ok bool) {
	if o.loc != nil {
		return o.loc.file, o.loc.offset, true
	}
	if fset == nil || !o.Pos.IsValid() {
		return "", 0, false
	}
	f := fset.File(o.Pos)
	if f == nil {
		return "", 0, false
	}
	return f.Name(), f.Offset(o.Pos), true
}
