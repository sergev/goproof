// Command gpverify checks an export of goproof again, with the kernel
// alone: it replays every record of the file into a new environment
// (doc/Export.md).
//
// Usage:
//
//	gpverify [-axioms] [-show] [-expect ref.gpx] [-maxmem=size] [-timeout=duration] file.gpx [names]
//
// It imports only the kernel, the reader of the format, and the guard of
// package limit, which can only make a check fail.
package main

import (
	"flag"
	"fmt"
	"io"
	"os"
	"runtime/debug"
	"slices"
	"strings"

	"goproof/export"
	"goproof/kernel"
	"goproof/limit"
)

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

// run verifies and returns the exit status: 0 if every record is accepted
// and every comparison holds, 1 if not, and 2 for a bad command line or
// an unreadable file.
func run(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("gpverify", flag.ContinueOnError)
	fs.SetOutput(stderr)
	axioms := fs.Bool("axioms", false, "list the axioms that each named declaration depends on, or those of the file")
	show := fs.Bool("show", false, "print the named declarations")
	expect := fs.String("expect", "", "compare with a reference export: its theorems' statements, and its other declarations")
	maxMem := limit.DefaultSize()
	fs.Var(&maxMem, "maxmem", "fail if the heap exceeds this size: bytes, KiB, MiB, or GiB")
	timeout := fs.Duration("timeout", 0, "fail a record that takes longer to check; 0 for no limit")
	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: gpverify [-axioms] [-show] [-expect ref.gpx] [-maxmem=size] [-timeout=duration] file.gpx [names]")
		fs.PrintDefaults()
	}
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() == 0 {
		fs.Usage()
		return 2
	}
	file := fs.Arg(0)
	var names []kernel.Name
	for _, s := range fs.Args()[1:] {
		n, ok := parseName(s)
		if !ok {
			fmt.Fprintf(stderr, "gpverify: bad name %q: want \"pkg\".A.B\n", s)
			return 2
		}
		names = append(names, n)
	}
	if *show && len(names) == 0 {
		fmt.Fprintln(stderr, "gpverify: -show needs names")
		return 2
	}
	defer debug.SetMemoryLimit(debug.SetMemoryLimit(int64(maxMem)))
	guard := limit.New(int64(maxMem))
	guard.Timeout = *timeout

	recs, code := read(file, stderr)
	if code != 0 {
		return code
	}
	var ref []kernel.Record
	if *expect != "" {
		if ref, code = read(*expect, stderr); code != 0 {
			return code
		}
	}
	env, err := replay(recs, guard)
	if err != nil {
		fmt.Fprintf(stderr, "%s: rejected: %v\n", file, err)
		return 1
	}
	fmt.Fprintf(stdout, "%s: ok, %d records\n", file, len(recs))

	code = 0
	for _, n := range names {
		if _, ok := env.Lookup(n); !ok {
			fmt.Fprintf(stderr, "%s: %s is not declared\n", file, n)
			code = 1
		}
	}
	if code != 0 {
		return code
	}
	if *axioms {
		if len(names) == 0 {
			for _, a := range declaredAxioms(env, recs) {
				fmt.Fprintln(stdout, a)
			}
		}
		for _, n := range names {
			as := axiomsOf(env, n)
			s := "none"
			if len(as) > 0 {
				s = strings.Join(as, " ")
			}
			fmt.Fprintf(stdout, "%s: %s\n", n, s)
		}
	}
	if *show {
		for _, n := range names {
			fmt.Fprint(stdout, showDecl(env, n))
		}
	}
	if *expect != "" {
		refEnv, err := replay(ref, guard)
		if err != nil {
			fmt.Fprintf(stderr, "%s: rejected: %v\n", *expect, err)
			return 1
		}
		diffs := compare(env, recs, refEnv, ref)
		for _, d := range diffs {
			fmt.Fprintf(stderr, "%s: %s\n", file, d)
		}
		if len(diffs) > 0 {
			return 1
		}
		fmt.Fprintf(stdout, "%s: as %s\n", file, *expect)
	}
	return code
}

// read reads an export, or reports why it cannot, with status 2.
func read(file string, stderr io.Writer) ([]kernel.Record, int) {
	f, err := os.Open(file)
	if err != nil {
		fmt.Fprintf(stderr, "gpverify: %v\n", err)
		return nil, 2
	}
	defer f.Close()
	recs, err := export.Read(f)
	if err != nil {
		fmt.Fprintf(stderr, "%s: %v\n", file, err)
		return nil, 2
	}
	return recs, 0
}

// replay adds the records to a new environment, in order, under the guard.
func replay(recs []kernel.Record, guard *limit.Guard) (*kernel.Env, error) {
	env := kernel.NewEnv()
	env.SetInterrupt(guard.Check)
	for i, r := range recs {
		guard.Begin()
		if err := env.Replay(r); err != nil {
			if r.Name.IsAnon() {
				return nil, fmt.Errorf("record %d (%s): %w", i+1, builtinName(r.Kind), err)
			}
			return nil, err
		}
	}
	return env, nil
}

func builtinName(k kernel.RecordKind) string {
	switch k {
	case kernel.RecInitNat:
		return "initnat"
	case kernel.RecInitString:
		return "initstring"
	case kernel.RecQuot:
		return "quot"
	}
	return "unknown"
}

// parseName parses a name as the kernel prints it: "pkg".A.B, or A.B.
func parseName(s string) (kernel.Name, bool) {
	pkg := ""
	if rest, ok := strings.CutPrefix(s, `"`); ok {
		i := strings.IndexByte(rest, '"')
		if i < 0 || !strings.HasPrefix(rest[i+1:], ".") {
			return kernel.Name{}, false
		}
		pkg, s = rest[:i], rest[i+2:]
	}
	parts := strings.Split(s, ".")
	for _, p := range parts {
		if p == "" || strings.Contains(p, `"`) {
			return kernel.Name{}, false
		}
	}
	return kernel.MkName(pkg, parts...), true
}

// axiomsOf returns the axioms that the declaration n depends on, through
// the types and values of all the declarations it uses, sorted. It is
// elab.Axioms, which the verifier may not import.
func axiomsOf(env *kernel.Env, n kernel.Name) []string {
	seen := map[kernel.Name]bool{}
	walked := map[*kernel.Expr]bool{}
	var out []string
	var visit func(n kernel.Name)
	var walk func(t *kernel.Expr)
	walk = func(t *kernel.Expr) {
		if walked[t] {
			return
		}
		walked[t] = true
		switch t.Kind() {
		case kernel.KConst:
			visit(t.ConstName())
		case kernel.KApp:
			walk(t.Fn())
			walk(t.Arg())
		case kernel.KLam, kernel.KPi:
			walk(t.Type())
			walk(t.Body())
		case kernel.KLet:
			walk(t.Type())
			walk(t.Value())
			walk(t.Body())
		case kernel.KProj:
			walk(t.Arg())
		}
	}
	visit = func(n kernel.Name) {
		if seen[n] {
			return
		}
		seen[n] = true
		d, ok := env.Lookup(n)
		if !ok {
			return
		}
		if d.Kind() == kernel.DAxiom {
			out = append(out, n.String())
		}
		walk(d.Type())
		if v := d.Value(); v != nil {
			walk(v)
		}
		switch d.Kind() {
		case kernel.DCtor:
			ci, _ := d.Ctor()
			visit(ci.Induct)
		case kernel.DRec:
			ri, _ := d.Rec()
			visit(ri.Induct)
		case kernel.DInduct:
			ii, _ := d.Inductive()
			for _, c := range ii.Ctors {
				visit(c)
			}
		}
	}
	visit(n)
	slices.Sort(out)
	return out
}

// declaredAxioms returns the axioms of the file: its axiom records, and
// Quot.Sound if it has quotients.
func declaredAxioms(env *kernel.Env, recs []kernel.Record) []string {
	var out []string
	for _, r := range recs {
		switch r.Kind {
		case kernel.RecAxiom:
			out = append(out, r.Name.String())
		case kernel.RecQuot:
			out = append(out, kernel.MkName("std/prelude", "Quot", "Sound").String())
		}
	}
	slices.Sort(out)
	return out
}

// showDecl prints a declaration in the kernel's notation: its kind, name,
// level parameters, and type; the value of a definition, and the
// constructors of an inductive type.
func showDecl(env *kernel.Env, n kernel.Name) string {
	d, _ := env.Lookup(n)
	var b strings.Builder
	header := func(kind string, d *kernel.Decl) {
		fmt.Fprintf(&b, "%s %s", kind, d.Name())
		if ps := d.LevelParams(); len(ps) > 0 {
			fmt.Fprintf(&b, "[%s]", strings.Join(ps, ", "))
		}
		fmt.Fprintf(&b, " : %s", d.Type().QualifiedString())
	}
	switch d.Kind() {
	case kernel.DAxiom:
		header("axiom", d)
	case kernel.DDef:
		header("def", d)
		fmt.Fprintf(&b, " :=\n  %s", d.Value().QualifiedString())
	case kernel.DThm:
		header("theorem", d)
	case kernel.DInduct:
		header("inductive", d)
		ii, _ := d.Inductive()
		for _, c := range ii.Ctors {
			cd, _ := env.Lookup(c)
			fmt.Fprintf(&b, "\n  | %s : %s", c, cd.Type().QualifiedString())
		}
	case kernel.DCtor:
		header("constructor", d)
	case kernel.DRec:
		header("eliminator", d)
	case kernel.DQuot:
		header("quotient", d)
	}
	b.WriteString("\n")
	return b.String()
}

// compare checks that every declaration of the reference is in env, the
// same up to binder names, except the proofs of theorems, and returns the
// differences.
func compare(env *kernel.Env, recs []kernel.Record, refEnv *kernel.Env, ref []kernel.Record) []string {
	var diffs []string
	has := map[kernel.RecordKind]bool{}
	for _, r := range recs {
		has[r.Kind] = true
	}
	for _, r := range ref {
		var names []kernel.Name
		switch r.Kind {
		case kernel.RecInitNat, kernel.RecInitString, kernel.RecQuot:
			if !has[r.Kind] {
				diffs = append(diffs, fmt.Sprintf("no %s", builtinName(r.Kind)))
			}
		case kernel.RecInductive:
			for _, it := range r.Types {
				names = append(names, it.Name)
				for _, c := range it.Ctors {
					names = append(names, c.Name)
				}
			}
		default:
			names = []kernel.Name{r.Name}
		}
		for _, n := range names {
			if d := sameDecl(env, refEnv, n); d != "" {
				diffs = append(diffs, fmt.Sprintf("%s: %s", n, d))
			}
		}
	}
	return diffs
}

// sameDecl compares the declaration n of env with that of refEnv, and
// returns how they differ, or "".
func sameDecl(env, refEnv *kernel.Env, n kernel.Name) string {
	want, _ := refEnv.Lookup(n)
	got, ok := env.Lookup(n)
	switch {
	case !ok:
		return "not declared"
	case got.Kind() != want.Kind():
		return "a different kind of declaration"
	case !slices.Equal(got.LevelParams(), want.LevelParams()):
		return "different level parameters"
	case !kernel.Equal(got.Type(), want.Type()):
		if got.Kind() == kernel.DThm {
			return "a different statement"
		}
		return "a different type"
	case got.Kind() == kernel.DDef && !kernel.Equal(got.Value(), want.Value()):
		return "a different value"
	}
	switch got.Kind() {
	case kernel.DInduct:
		gi, _ := got.Inductive()
		wi, _ := want.Inductive()
		if !slices.Equal(gi.All, wi.All) || gi.NumParams != wi.NumParams || !slices.Equal(gi.Ctors, wi.Ctors) {
			return "a different inductive group"
		}
	case kernel.DCtor:
		gc, _ := got.Ctor()
		wc, _ := want.Ctor()
		if gc != wc {
			return "a different constructor"
		}
	}
	return ""
}
