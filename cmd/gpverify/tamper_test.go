package main

import (
	"slices"
	"strings"
	"testing"

	"goproof/kernel"
)

// The package that the tampering tests edit.
const pkgT = `package a

type T inductive {
	Leaf
	Node(l, r T)
}

func Double(n Nat) Nat { n + n }

func Ty() Type(1) { Type }

theorem DoubleTwo() Double(2) == 4 { rfl }

theorem DoubleThree() Double(3) == 6 { rfl }
`

// tampered checks pkgT, lets edit change its records, and writes the
// result to a file.
func tampered(t *testing.T, edit func(recs []kernel.Record, at func(string) int) []kernel.Record) string {
	t.Helper()
	recs := checkModule(t, map[string]string{"a/a.gp": pkgT}, "a").Records()
	at := func(name string) int {
		for i, r := range recs {
			if r.Name == aName(name) {
				return i
			}
		}
		t.Fatalf("no record %s", name)
		return -1
	}
	return writeExport(t, edit(slices.Clone(recs), at))
}

func aName(name string) kernel.Name {
	return kernel.MkName("example.com/x/a", strings.Split(name, ".")...)
}

func pc(parts ...string) *kernel.Expr { return kernel.Const(kernel.MkName("std/prelude", parts...)) }

// TestTampered: each edit is rejected, and the error names where.
func TestTampered(t *testing.T) {
	nat := pc("Nat")
	for _, c := range []struct {
		name string
		edit func(recs []kernel.Record, at func(string) int) []kernel.Record
		want string
	}{
		{"a changed proof", func(recs []kernel.Record, at func(string) int) []kernel.Record {
			recs[at("DoubleTwo")].Value = recs[at("DoubleThree")].Value
			return recs
		}, `"example.com/x/a".DoubleTwo`},
		{"a changed statement", func(recs []kernel.Record, at func(string) int) []kernel.Record {
			r := &recs[at("DoubleTwo")]
			f, args := kernel.AppArgs(r.Type)
			r.Type = kernel.App(f, args[0], args[1], kernel.NatLitU(5))
			return recs
		}, `"example.com/x/a".DoubleTwo`},
		{"a use before the declaration", func(recs []kernel.Record, at func(string) int) []kernel.Record {
			i := at("Double")
			r := recs[i]
			recs = slices.Delete(recs, i, i+1)
			return append(recs, r)
		}, `"example.com/x/a".DoubleTwo`},
		{"a name declared twice", func(recs []kernel.Record, at func(string) int) []kernel.Record {
			i := at("Double")
			return slices.Insert(recs, i+1, recs[i])
		}, `"example.com/x/a".Double: already declared`},
		{"quotients before Eq", func(recs []kernel.Record, at func(string) int) []kernel.Record {
			i := slices.IndexFunc(recs, func(r kernel.Record) bool { return r.Kind == kernel.RecQuot })
			r := recs[i]
			recs = slices.Delete(recs, i, i+1)
			return slices.Insert(recs, 1, r)
		}, "(quot)"},
		{"no initnat", func(recs []kernel.Record, at func(string) int) []kernel.Record {
			return recs[1:]
		}, "Nat"},
		{"two initnats", func(recs []kernel.Record, at func(string) int) []kernel.Record {
			return slices.Insert(recs, 5, recs[0])
		}, "(initnat)"},
		{"an eliminator as a definition", func(recs []kernel.Record, at func(string) int) []kernel.Record {
			r := recs[at("Double")]
			r.Name = aName("T.Rec")
			return slices.Insert(recs, at("T")+1, r)
		}, `"example.com/x/a".T.Rec: already declared`},
		{"a constructor as an axiom", func(recs []kernel.Record, at func(string) int) []kernel.Record {
			r := kernel.Record{Kind: kernel.RecAxiom, Name: aName("T.Leaf"), Type: aConst("T")}
			return slices.Insert(recs, at("T")+1, r)
		}, `"example.com/x/a".T.Leaf: already declared`},
		{"a non-positive type", func(recs []kernel.Record, at func(string) int) []kernel.Record {
			r := &recs[at("T")]
			types := slices.Clone(r.Types)
			types[0].Ctors = slices.Clone(types[0].Ctors)
			tt := aConst("T")
			types[0].Ctors[1].Type = kernel.Pi("f", kernel.BDefault, kernel.Pi("x", kernel.BDefault, tt, nat), tt)
			r.Types = types
			return recs
		}, `"example.com/x/a".T`},
		{"Type : Type", func(recs []kernel.Record, at func(string) int) []kernel.Record {
			r := &recs[at("Ty")]
			r.Type = kernel.Sort(kernel.LNum(1))
			return recs
		}, `"example.com/x/a".Ty`},
	} {
		code, _, errs := verify(tampered(t, c.edit))
		t.Logf("%s: %s", c.name, errs)
		if code != 1 || !strings.Contains(errs, "rejected") || !strings.Contains(errs, c.want) {
			t.Errorf("%s: exit %d: %s", c.name, code, errs)
		}
	}
}

func aConst(name string) *kernel.Expr { return kernel.Const(aName(name)) }

// TestAddedAxiom: an axiom is accepted, and listed for the theorem that
// uses it, and for no other.
func TestAddedAxiom(t *testing.T) {
	file := tampered(t, func(recs []kernel.Record, at func(string) int) []kernel.Record {
		magic := kernel.Pi("p", kernel.BDefault, kernel.Sort(kernel.LZero()), kernel.BVar(0))
		i := at("DoubleTwo")
		r := &recs[i]
		r.Value = kernel.App(aConst("Magic"), r.Type)
		return slices.Insert(recs, i, kernel.Record{Kind: kernel.RecAxiom, Name: aName("Magic"), Type: magic})
	})
	code, out, errs := verify("-axioms", file, `"example.com/x/a".DoubleTwo`, `"example.com/x/a".DoubleThree`)
	if code != 0 || !strings.Contains(out, `"example.com/x/a".DoubleTwo: "example.com/x/a".Magic`) ||
		!strings.Contains(out, `"example.com/x/a".DoubleThree: none`) {
		t.Errorf("exit %d: %s%s", code, out, errs)
	}
}
