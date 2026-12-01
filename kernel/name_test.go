package kernel

import (
	"slices"
	"testing"
)

func TestName(t *testing.T) {
	succ := MkName("std/nat", "Nat", "Succ")
	if got := succ.String(); got != `"std/nat".Nat.Succ` {
		t.Errorf("String = %s", got)
	}
	if succ != MkName("std/nat", "Nat", "Succ") {
		t.Error("equal names differ")
	}
	if succ == MkName("std/int", "Nat", "Succ") {
		t.Error("names in different packages are equal")
	}
	if succ.Pkg() != "std/nat" || !slices.Equal(succ.Parts(), []string{"Nat", "Succ"}) {
		t.Errorf("split = %q %q", succ.Pkg(), succ.Parts())
	}
	if succ.Last() != "Succ" {
		t.Errorf("Last = %s", succ.Last())
	}
	nat := succ.Prefix()
	if nat != MkName("std/nat", "Nat") {
		t.Errorf("Prefix = %s", nat)
	}
	if nat.Append("Rec") != MkName("std/nat", "Nat", "Rec") {
		t.Error("Append")
	}
	if pkg := nat.Prefix(); pkg.String() != `"std/nat"` || !pkg.Prefix().IsAnon() {
		t.Errorf("Prefix chain: %s, %s", pkg, pkg.Prefix())
	}
}

func TestNameWithoutPackage(t *testing.T) {
	n := MkName("", "A", "B")
	if n.String() != "A.B" || n.Pkg() != "" || n.Last() != "B" {
		t.Errorf("got %s %q %s", n, n.Pkg(), n.Last())
	}
	if !MkName("").IsAnon() || !(Name{}).IsAnon() || (Name{}).String() != "" {
		t.Error("anonymous name")
	}
}

func TestNameInvalid(t *testing.T) {
	for _, parts := range [][]string{{""}, {"a.b"}, {`a"b`}} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("MkName(%q) did not panic", parts)
				}
			}()
			MkName("p", parts...)
		}()
	}
}
