package kernel

import (
	"strings"
	"unique"
)

// Name is a fully qualified name: the import path of a package followed by
// name components, as in "std/nat".Nat.Succ (spec §8.9). Names are interned,
// so == compares them in constant time. The zero Name is the anonymous name.
type Name struct {
	h unique.Handle[string]
}

// MkName returns the name with the given import path and components.
// It panics if a component is empty or contains '.' or '"', or if the
// path contains '"'.
func MkName(pkg string, parts ...string) Name {
	if strings.ContainsRune(pkg, '"') {
		panic("kernel: invalid package path " + pkg)
	}
	var b strings.Builder
	if pkg != "" {
		b.WriteByte('"')
		b.WriteString(pkg)
		b.WriteByte('"')
	}
	for i, p := range parts {
		if p == "" || strings.ContainsAny(p, `."`) {
			panic("kernel: invalid name component " + p)
		}
		if i > 0 || pkg != "" {
			b.WriteByte('.')
		}
		b.WriteString(p)
	}
	if b.Len() == 0 {
		return Name{}
	}
	return Name{unique.Make(b.String())}
}

// IsAnon reports whether n is the anonymous name.
func (n Name) IsAnon() bool { return n == Name{} }

// String returns the canonical form: "pkg".A.B, or A.B without a package.
func (n Name) String() string {
	if n.IsAnon() {
		return ""
	}
	return n.h.Value()
}

// split returns the package path and the components of n.
func (n Name) split() (string, []string) {
	s := n.String()
	pkg := ""
	if strings.HasPrefix(s, `"`) {
		end := strings.IndexByte(s[1:], '"') + 1
		pkg = s[1:end]
		s = strings.TrimPrefix(s[end+1:], ".")
	}
	if s == "" {
		return pkg, nil
	}
	return pkg, strings.Split(s, ".")
}

// Pkg returns the import path of n.
func (n Name) Pkg() string {
	pkg, _ := n.split()
	return pkg
}

// Parts returns the name components of n, without the package.
func (n Name) Parts() []string {
	_, parts := n.split()
	return parts
}

// Last returns the last component of n, or "" if it has none.
func (n Name) Last() string {
	parts := n.Parts()
	if len(parts) == 0 {
		return ""
	}
	return parts[len(parts)-1]
}

// Append returns n extended with more components, as in Nat.Rec.
func (n Name) Append(parts ...string) Name {
	pkg, old := n.split()
	return MkName(pkg, append(old, parts...)...)
}

// Prefix returns n without its last component.
func (n Name) Prefix() Name {
	pkg, parts := n.split()
	if len(parts) == 0 {
		return Name{}
	}
	return MkName(pkg, parts[:len(parts)-1]...)
}
