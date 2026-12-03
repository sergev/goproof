package elab

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"slices"

	"goproof/kernel"
	"goproof/syntax"
)

// Checking a package again (doc/Editor.md §5). The declarations are
// elaborated as usual, but each one whose record equals the next of the
// previous check, which the last Truncate of the environment kept, is put
// back by Env.Readd instead of being checked again; and a theorem whose
// source and context are those of the previous check takes its proof from
// the record instead of running its tactics. The first declaration that
// differs ends it: the kernel checks it and all after it.

// The Add methods of the elaborator.

func (c *checker) addAxiom(n kernel.Name, lps []string, ty *kernel.Expr) error {
	if c.readd(kernel.Record{Kind: kernel.RecAxiom, Name: n, LevelParams: lps, Type: ty}) {
		return nil
	}
	return c.env.AddAxiom(n, lps, ty)
}

func (c *checker) addDefinition(n kernel.Name, lps []string, ty, val *kernel.Expr) error {
	if c.readd(kernel.Record{Kind: kernel.RecDefinition, Name: n, LevelParams: lps, Type: ty, Value: val}) {
		return nil
	}
	return c.env.AddDefinition(n, lps, ty, val)
}

func (c *checker) addTheorem(n kernel.Name, lps []string, ty, val *kernel.Expr) error {
	if c.readd(kernel.Record{Kind: kernel.RecTheorem, Name: n, LevelParams: lps, Type: ty, Value: val}) {
		return nil
	}
	return c.env.AddTheorem(n, lps, ty, val)
}

func (c *checker) addInductive(lps []string, nparams int, types []kernel.IndType) error {
	if c.readd(kernel.Record{Kind: kernel.RecInductive, Name: types[0].Name, LevelParams: lps, NumParams: nparams, Types: types}) {
		return nil
	}
	return c.env.AddInductive(lps, nparams, types)
}

// readd puts back the next record of the previous check if it is r.
func (c *checker) readd(r kernel.Record) bool {
	if !c.reusing {
		return false
	}
	if c.env.Readd(r) {
		c.pkg.Readded++
		return true
	}
	c.reusing = false
	return false
}

// KeepProofs completes an interrupted check with the theorems that it did
// not reach in prev, the check before it: their records follow its own
// among those that the environment keeps, so a check after it may take
// their proofs over.
func (p *Package) KeepProofs(prev *Package) {
	if prev == nil {
		return
	}
	for n, k := range prev.proofs {
		if _, ok := p.proofs[n]; !ok {
			p.proofs[n] = k
		}
	}
	if p.Info == nil || prev.Info == nil {
		return
	}
	for n, pi := range prev.Info.proofs {
		if p.Info.proofs == nil {
			p.Info.proofs = map[kernel.Name]proofInfo{}
		}
		if _, ok := p.Info.proofs[n]; !ok {
			p.Info.proofs[n] = pi
		}
	}
}

// reusedProof returns the proof of the theorem m from the previous check,
// if the theorem is the next record, with the same statement, and its
// source and context are unchanged: key is proofKey's.
func (c *checker) reusedProof(m *member, key string) *kernel.Expr {
	if !c.reusing || c.conf.Prev == nil || key == "" || c.conf.Prev.proofs[m.di.obj.KName] != key {
		return nil
	}
	r, ok := c.env.Next()
	if !ok || r.Kind != kernel.RecTheorem || r.Name != m.di.obj.KName || !slices.Equal(r.LevelParams, m.lps) || !kernel.Equal(r.Type, m.ty) {
		return nil
	}
	return r.Value
}

// proofKey returns a hash of what the proof of a theorem depends on
// besides the declarations before it, which Readd compares: its source,
// the variables in scope, the imports of its file, and the @simp theorems
// and instances of the package so far.
func (c *checker) proofKey(di *declInfo) string {
	h := sha256.New()
	write := func(s string) {
		h.Write([]byte(s))
		h.Write([]byte{0})
	}
	text := func(n syntax.Node) {
		f := c.fset.File(n.Pos())
		if f == nil {
			write("?")
			return
		}
		src := f.Src()
		write(string(src[f.Offset(n.Pos()):f.Offset(n.End())]))
	}
	text(di.decl)
	seen := map[syntax.Decl]bool{}
	for _, v := range di.vars {
		if d := v.info.decl; !seen[d] {
			seen[d] = true
			text(d)
		}
	}
	for _, imp := range di.file.Imports {
		text(imp)
	}
	for _, s := range c.pkg.Simps {
		write(s.String())
	}
	for _, s := range c.pkg.Autos {
		write("auto " + s.String())
	}
	for _, s := range c.pkg.Forwards {
		write("forward " + s.String())
	}
	for _, in := range c.pkg.Instances {
		write(fmt.Sprint(in.Obj.KName, in.Class, in.Priority))
	}
	return hex.EncodeToString(h.Sum(nil))
}
