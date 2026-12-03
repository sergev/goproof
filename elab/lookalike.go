package elab

import "goproof/syntax"

// lookalikes warns about different identifiers declared in the package
// that have the same skeleton (spec §4.4.1, rule 2): top-level names,
// members, parameters, and local names. Each identifier is reported once,
// at its first declaration after the one it looks like.
func (c *checker) lookalikes() {
	first := map[string]*syntax.Ident{} // by skeleton
	warned := map[string]bool{}
	visit := func(id *syntax.Ident) {
		if id == nil || id.Name == "_" {
			return
		}
		sk := syntax.Skeleton(id.Name)
		prev := first[sk]
		if prev == nil {
			first[sk] = id
			return
		}
		if prev.Name != id.Name && !warned[id.Name] {
			warned[id.Name] = true
			c.warningf(id.Pos(), "%s looks like %s", id.Name, prev.Name).
				Notef(prev.Pos(), "%s is declared here", prev.Name)
		}
	}
	for _, f := range c.files {
		for _, d := range f.Decls {
			declaredIdents(d, visit)
		}
	}
}

// declaredIdents calls f for each identifier that n declares, in source
// order.
func declaredIdents(n syntax.Node, f func(*syntax.Ident)) {
	params := func(ps []*syntax.ParamDecl) {
		for _, p := range ps {
			for _, id := range p.Names {
				f(id)
			}
		}
	}
	sig := func(s *syntax.Signature) {
		if s != nil {
			params(s.Implicit)
			params(s.Explicit)
		}
	}
	syntax.Inspect(n, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.FuncDecl:
			f(n.Name)
			if n.Recv != nil {
				f(n.Recv.Name)
			}
			sig(n.Sig)
		case *syntax.TheoremDecl:
			f(n.Name)
			if n.Recv != nil {
				f(n.Recv.Name)
			}
			sig(n.Sig)
		case *syntax.AxiomDecl:
			f(n.Name)
			if n.Recv != nil {
				f(n.Recv.Name)
			}
			sig(n.Sig)
		case *syntax.TypeDecl:
			f(n.Name)
			params(n.Params)
		case *syntax.InstanceDecl:
			f(n.Name)
			params(n.Params)
		case *syntax.ExplicitVar:
			for _, id := range n.Names {
				f(id)
			}
		case *syntax.ImplicitVar:
			params(n.Params)
		case *syntax.Inductive:
			params(n.Indices)
		case *syntax.Ctor:
			f(n.Name)
			params(n.Implicit)
			params(n.Fields)
		case *syntax.NamedField:
			for _, id := range n.Names {
				f(id)
			}
		case *syntax.Method:
			f(n.Name)
			sig(n.Sig)
		case *syntax.FuncType:
			sig(n.Sig)
		case *syntax.Forall:
			sig(n.Sig)
		case *syntax.Exists:
			params(n.Params)
		case *syntax.FuncLit:
			sig(n.Sig)
		case *syntax.If:
			f(n.Name)
		case *syntax.Define:
			for _, id := range n.Names {
				f(id)
			}
		case *syntax.VarDef:
			for _, id := range n.Names {
				f(id)
			}
		}
		return true
	})
}
