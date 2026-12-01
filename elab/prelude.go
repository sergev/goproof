package elab

import (
	"fmt"
	"io/fs"
	"slices"
	"strings"

	"goproof/diag"
	"goproof/kernel"
	"goproof/std"
	"goproof/syntax"
)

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
	var files []*syntax.SourceFile
	for _, name := range names {
		src, err := fs.ReadFile(std.Prelude, name)
		if err != nil {
			return nil, err
		}
		f, errs := syntax.ParseFile(fset, "std/"+name, src)
		diags.AddSyntax(errs)
		files = append(files, f)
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
	// true and false are predeclared in their own right (§6.13).
	for _, n := range []string{"true", "false"} {
		pkg.Scope[n] = pkg.Scope["Bool"].Members[n]
	}
	return pkg, nil
}
