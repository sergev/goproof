package elab

import "goproof/kernel"

// declareKernel adds the kernel declaration n to scope: a top-level object,
// or a member of the namespace of its prefix, which must already be there.
// Constructors of structures also declare the fields. It is used for the
// kernel's built-in declarations, and for tests.
func declareKernel(env *kernel.Env, scope map[string]*Object, n kernel.Name) *Object {
	d, ok := env.Lookup(n)
	if !ok {
		return nil
	}
	obj := &Object{Name: n.Last(), KName: n, state: stateDone}
	switch d.Kind() {
	case kernel.DAxiom:
		obj.Kind = ObjAxiom
	case kernel.DDef:
		obj.Kind = ObjFunc
	case kernel.DThm:
		obj.Kind = ObjTheorem
	case kernel.DInduct:
		obj.Kind = ObjInductive
		if ii, _ := d.Inductive(); ii.IsStruct {
			obj.Kind = ObjStruct
		}
	case kernel.DCtor:
		obj.Kind = ObjCtor
	case kernel.DRec:
		obj.Kind = ObjRec
	case kernel.DQuot:
		obj.Kind = ObjFunc
	}
	parts := n.Parts()
	if len(parts) == 1 {
		scope[obj.Name] = obj
	} else {
		parent := scope[parts[0]]
		for _, p := range parts[1 : len(parts)-1] {
			if parent == nil {
				return nil
			}
			parent = parent.Members[p]
		}
		if parent == nil {
			return nil
		}
		if parent.Members == nil {
			parent.Members = map[string]*Object{}
		}
		obj.Parent = parent
		parent.Members[obj.Name] = obj
	}
	if obj.Kind == ObjInductive || obj.Kind == ObjStruct {
		ii, _ := d.Inductive()
		for _, c := range ii.Ctors {
			declareKernel(env, scope, c)
		}
		declareKernel(env, scope, n.Append("Rec"))
		if ii.IsStruct {
			declareFields(env, obj, ii)
		}
	}
	return obj
}

// declareFields declares the fields of a structure, named after the
// constructor's parameters.
func declareFields(env *kernel.Env, obj *Object, ii kernel.InductiveInfo) {
	c, _ := env.Lookup(ii.Ctors[0])
	t := c.Type()
	for i := 0; t.Kind() == kernel.KPi; i++ {
		if i >= ii.NumParams {
			name := t.Name()
			if name != "" && name != "_" && obj.Members[name] == nil {
				obj.Members[name] = &Object{Kind: ObjField, Name: name, KName: obj.KName,
					Parent: obj, Index: i - ii.NumParams, state: stateDone}
			}
		}
		t = t.Body()
	}
}
