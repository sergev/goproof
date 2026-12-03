package elab

import (
	"fmt"
	"io/fs"
	"maps"
	"slices"
	"strings"

	"goproof/diag"
	"goproof/kernel"
	"goproof/std"
	"goproof/syntax"
)

// lateFiles are the files of the prelude checked after the others, once
// quotients are added: Funext uses Quot.Sound, and the classes and the
// reflection of ring use the whole prelude, tactics included.
var lateFiles = map[string]bool{
	"prelude/funext.gp":   true,
	"prelude/algebra.gp":  true,
	"prelude/ring.gp":     true,
	"prelude/linarith.gp": true,
}

// LoadPrelude elaborates the prelude, std/prelude, into env, which must
// be empty. It declares the kernel's built-in types first, and enables
// string literals and quotients once the prelude has declared what they
// need (spec §8.2). The result is the universe block of other packages.
func LoadPrelude(fset *syntax.FileSet, env *kernel.Env) (*Package, error) {
	if err := env.InitNat(); err != nil {
		return nil, err
	}
	names, err := fs.Glob(std.Prelude, "prelude/*.gp")
	if err != nil {
		return nil, err
	}
	slices.Sort(names)
	diags := diag.NewList(fset)
	var files, late []*syntax.SourceFile
	for _, name := range names {
		src, err := fs.ReadFile(std.Prelude, name)
		if err != nil {
			return nil, err
		}
		f, errs := syntax.ParseFile(fset, "std/"+name, src)
		diags.AddSyntax(errs)
		if lateFiles[name] {
			late = append(late, f)
		} else {
			files = append(files, f)
		}
	}
	var builtins []kernel.Name
	for _, n := range []string{"Nat", "Bool"} {
		builtins = append(builtins, kernel.MkName(preludePath, n))
	}
	for _, n := range []string{"Pred", "Add", "Sub", "Mul", "Div", "Mod", "Pow", "Beq", "Ble", "DivAux", "ModAux"} {
		builtins = append(builtins, kernel.MkName(preludePath, "Nat", n))
	}
	var pkg *Package
	if diags.ErrorCount() == 0 {
		pkg = Check(fset, files, env, &Config{Path: preludePath, builtins: builtins}, diags)
	}
	if len(diags.Diagnostics()) > 0 {
		var b strings.Builder
		diags.Print(&b, false)
		return nil, fmt.Errorf("prelude:\n%s", b.String())
	}
	if err := env.InitString(); err != nil {
		return nil, err
	}
	if err := env.AddQuot(); err != nil {
		return nil, err
	}
	declareKernel(env, pkg.Scope, kernel.MkName(preludePath, "Quot"))
	for _, n := range []string{"Mk", "Lift", "Ind", "Sound"} {
		declareKernel(env, pkg.Scope, kernel.MkName(preludePath, "Quot", n))
	}
	// The files that need quotients.
	if late != nil {
		more := Check(fset, late, env, &Config{Path: preludePath, Universe: pkg}, diags)
		if len(diags.Diagnostics()) > 0 {
			var b strings.Builder
			diags.Print(&b, false)
			return nil, fmt.Errorf("prelude:\n%s", b.String())
		}
		for name, o := range more.Scope {
			pkg.Scope[name] = o
		}
		for t, ms := range more.Methods {
			if pkg.Methods[t] == nil {
				pkg.Methods[t] = map[string]*Object{}
			}
			maps.Copy(pkg.Methods[t], ms)
		}
		pkg.Simps = append(pkg.Simps, more.Simps...)
		pkg.Autos = append(pkg.Autos, more.Autos...)
		pkg.Forwards = append(pkg.Forwards, more.Forwards...)
		pkg.Instances = append(pkg.Instances, more.Instances...)
	}
	// true and false are predeclared in their own right (§6.13).
	for _, n := range []string{"true", "false"} {
		pkg.Scope[n] = pkg.Scope["Bool"].Members[n]
	}
	return pkg, nil
}
