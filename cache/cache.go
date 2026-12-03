package cache

import (
	"bytes"
	"crypto/sha256"
	"encoding/gob"
	"encoding/hex"
	"errors"
	"os"
	"path/filepath"
	"slices"

	"goproof/elab"
	"goproof/kernel"
)

// Version changes whenever the format of entries, or what the elaborator
// stores in a view, changes: entries of another version are not used.
const Version = "goproof-cache-9"

// Entry is a checked package: its kernel declarations, the elaborator's
// view of it, and the output of its directives.
type Entry struct {
	Key     string // see Key
	Records []kernel.Record
	View    elab.View
	Output  []byte
}

// Key returns the key of a package: a hash of the cache version, its
// import path, its files, and the keys of the packages it imports, so
// that a change to any of them gives a new key.
func Key(path string, files map[string][]byte, imports map[string]string) string {
	h := sha256.New()
	write := func(s string) {
		h.Write([]byte(s))
		h.Write([]byte{0})
	}
	write(Version)
	write(path)
	for _, name := range slicesSorted(files) {
		write(filepath.Base(name))
		write(string(files[name]))
	}
	for _, p := range slicesSorted(imports) {
		write(p)
		write(imports[p])
	}
	return hex.EncodeToString(h.Sum(nil))
}

func slicesSorted[V any](m map[string]V) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	return keys
}

// Dir returns the cache directory: $GOPROOFCACHE, or goproof in the
// user's cache directory.
func Dir() (string, error) {
	if d := os.Getenv("GOPROOFCACHE"); d != "" {
		return d, nil
	}
	d, err := os.UserCacheDir()
	if err != nil {
		return "", err
	}
	return filepath.Join(d, "goproof"), nil
}

// file returns the file of the package path in dir.
func file(dir, path string) string {
	h := sha256.Sum256([]byte(path))
	return filepath.Join(dir, hex.EncodeToString(h[:12])+".gpo")
}

// The encoded form of an entry.

type encObject struct {
	Kind         uint8
	Name         string
	KName        encName
	Index        int
	Failed       bool
	Recursive    bool
	NoUnfold     bool
	Members      []encObject
	Parents      []encParent
	Class        bool
	ClassMembers []string
}

type encParent struct {
	Name   string
	Type   encName
	Stored bool
}

type encMethods struct {
	Type    encName
	Methods []encObject
}

type encEntry struct {
	Version   string
	Key       string
	Records   []byte // with the auxiliary types' occurrences after them
	Name      string
	Path      string
	Scope     []encObject
	Methods   []encMethods
	Nested    []encName
	Instances []encInstance
	Simps     []encName
	Autos     []encName
	Forwards  []encName
	Output    []byte
}

type encInstance struct {
	Name, Class encName
	Priority    int
}

func nameOf(n kernel.Name) encName { return encName{n.Pkg(), n.Parts()} }

func objectOf(o elab.ObjectView) encObject {
	e := encObject{Kind: uint8(o.Kind), Name: o.Name, KName: nameOf(o.KName), Index: o.Index,
		Failed: o.Failed, Recursive: o.Recursive, NoUnfold: o.NoUnfold}
	for _, m := range o.Members {
		e.Members = append(e.Members, objectOf(m))
	}
	for _, p := range o.Parents {
		e.Parents = append(e.Parents, encParent{p.Name, nameOf(p.Type), p.Stored})
	}
	e.Class, e.ClassMembers = o.Class, o.ClassMembers
	return e
}

// Store writes the entry of the package path to dir.
func Store(dir, path string, e *Entry) error {
	var occs []*kernel.Expr
	ee := encEntry{Version: Version, Key: e.Key, Name: e.View.Name, Path: e.View.Path, Output: e.Output}
	for _, n := range e.View.Nested {
		ee.Nested = append(ee.Nested, nameOf(n.Name))
		occs = append(occs, n.Occ)
	}
	recs, err := encode(e.Records, occs)
	if err != nil {
		return err
	}
	ee.Records = recs
	for _, o := range e.View.Scope {
		ee.Scope = append(ee.Scope, objectOf(o))
	}
	for _, in := range e.View.Instances {
		ee.Instances = append(ee.Instances, encInstance{nameOf(in.Name), nameOf(in.Class), in.Priority})
	}
	for _, n := range e.View.Simps {
		ee.Simps = append(ee.Simps, nameOf(n))
	}
	for _, n := range e.View.Forwards {
		ee.Forwards = append(ee.Forwards, nameOf(n))
	}
	for _, n := range e.View.Autos {
		ee.Autos = append(ee.Autos, nameOf(n))
	}
	for _, m := range e.View.Methods {
		em := encMethods{Type: nameOf(m.Type)}
		for _, o := range m.Methods {
			em.Methods = append(em.Methods, objectOf(o))
		}
		ee.Methods = append(ee.Methods, em)
	}
	var b bytes.Buffer
	if err := gob.NewEncoder(&b).Encode(&ee); err != nil {
		return err
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	f, err := os.CreateTemp(dir, "tmp-*.gpo")
	if err != nil {
		return err
	}
	_, werr := f.Write(b.Bytes())
	cerr := f.Close()
	if werr != nil || cerr != nil {
		os.Remove(f.Name())
		return errors.Join(werr, cerr)
	}
	return os.Rename(f.Name(), file(dir, path))
}

// Load reads the entry of the package path from dir, if it has the key.
// It returns nil if there is none, or it cannot be read.
func Load(dir, path, key string) *Entry {
	data, err := os.ReadFile(file(dir, path))
	if err != nil {
		return nil
	}
	e, err := decodeEntry(data)
	if err != nil || e.Key != key || e.View.Path != path {
		return nil
	}
	return e
}

func decodeEntry(data []byte) (e *Entry, err error) {
	var ee encEntry
	if err := gob.NewDecoder(bytes.NewReader(data)).Decode(&ee); err != nil {
		return nil, err
	}
	if ee.Version != Version {
		return nil, errors.New("cache: another version")
	}
	recs, occs, err := decode(ee.Records)
	if err != nil {
		return nil, err
	}
	if len(occs) != len(ee.Nested) {
		return nil, errCorrupt
	}
	defer func() {
		if r := recover(); r != nil {
			e, err = nil, errCorrupt
		}
	}()
	e = &Entry{Key: ee.Key, Records: recs, Output: ee.Output, View: elab.View{Name: ee.Name, Path: ee.Path}}
	for i, n := range ee.Nested {
		e.View.Nested = append(e.View.Nested, elab.NestedView{Name: kernel.MkName(n.Pkg, n.Parts...), Occ: occs[i]})
	}
	for _, o := range ee.Scope {
		e.View.Scope = append(e.View.Scope, viewOf(o))
	}
	for _, in := range ee.Instances {
		e.View.Instances = append(e.View.Instances, elab.InstanceView{Name: kernel.MkName(in.Name.Pkg, in.Name.Parts...), Class: kernel.MkName(in.Class.Pkg, in.Class.Parts...), Priority: in.Priority})
	}
	for _, n := range ee.Simps {
		e.View.Simps = append(e.View.Simps, kernel.MkName(n.Pkg, n.Parts...))
	}
	for _, n := range ee.Forwards {
		e.View.Forwards = append(e.View.Forwards, kernel.MkName(n.Pkg, n.Parts...))
	}
	for _, n := range ee.Autos {
		e.View.Autos = append(e.View.Autos, kernel.MkName(n.Pkg, n.Parts...))
	}
	for _, m := range ee.Methods {
		mv := elab.MethodsView{Type: kernel.MkName(m.Type.Pkg, m.Type.Parts...)}
		for _, o := range m.Methods {
			mv.Methods = append(mv.Methods, viewOf(o))
		}
		e.View.Methods = append(e.View.Methods, mv)
	}
	return e, nil
}

func viewOf(o encObject) elab.ObjectView {
	if elab.ObjKind(o.Kind) > elab.ObjVar {
		panic("invalid kind")
	}
	v := elab.ObjectView{Kind: elab.ObjKind(o.Kind), Name: o.Name, KName: kernel.MkName(o.KName.Pkg, o.KName.Parts...),
		Index: o.Index, Failed: o.Failed, Recursive: o.Recursive, NoUnfold: o.NoUnfold}
	for _, m := range o.Members {
		v.Members = append(v.Members, viewOf(m))
	}
	for _, p := range o.Parents {
		v.Parents = append(v.Parents, elab.ParentView{Name: p.Name, Type: kernel.MkName(p.Type.Pkg, p.Type.Parts...), Stored: p.Stored})
	}
	v.Class, v.ClassMembers = o.Class, o.ClassMembers
	return v
}

func readFile(name string) ([]byte, error) { return os.ReadFile(name) }

// Use adds the package path from the cache in dir to env, through the
// kernel, which checks its declarations again, and returns it with the
// output of its directives. It returns nil if there is no usable entry,
// and env is then as it was. An interrupted replay is an error.
func Use(env *kernel.Env, prelude *elab.Package, imports []*elab.Package, dir, path, key string) (*elab.Package, []byte, error) {
	e := Load(dir, path, key)
	if e == nil {
		return nil, nil, nil
	}
	start := len(env.Records())
	for _, r := range e.Records {
		if err := env.Replay(r); err != nil {
			env.Truncate(start)
			if ke, ok := err.(*kernel.Error); ok && ke.Cause != nil {
				return nil, nil, ke.Cause
			}
			return nil, nil, nil
		}
	}
	pkg, ok := elab.Restore(e.View, prelude, imports)
	if !ok {
		env.Truncate(start)
		return nil, nil, nil
	}
	return pkg, e.Output, nil
}
