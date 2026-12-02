// Package strings defines functions on characters and strings, through
// their code points and lists of characters, and proves facts about them.
package strings

import "std/list"

// The code point of a character.
func (c Char) ToNat() Nat { c.val }

// The number of characters.
func (s String) Length() Nat { s.data.Length() }

// s followed by t.
func (s String) Append(t String) String { String.Mk(s.data.Append(t.data)) }

// The string of a list of characters.
func OfList(cs List[Char]) String { String.Mk(cs) }

// Characters are equal when their code points are.
theorem (c Char) Ext(d Char, h c.val == d.val) c == d {
	cases c {
	case OfNat(m):
		cases d {
		case OfNat(n):
			var e m == n = h
			rewrite e
		}
	}
}

@simp
theorem ToNatOfNat(n Nat) Char.OfNat(n).ToNat() == n { rfl }

// Strings are equal when their characters are.
theorem (s String) Ext(t String, h s.data == t.data) s == t {
	cases s {
	case Mk(a):
		cases t {
		case Mk(b):
			var e a == b = h
			rewrite e
		}
	}
}

@simp
theorem DataOfList(cs List[Char]) OfList(cs).data == cs { rfl }

@simp
theorem (s String) OfListData() OfList(s.data) == s { rfl }

@simp
theorem (s String) DataAppend(t String) s.Append(t).data == s.data.Append(t.data) { rfl }

@simp
theorem (s String) LengthAppend(t String) s.Append(t).Length() == s.Length() + t.Length() {
	exact s.data.LengthAppend(t.data)
}

@simp
theorem (s String) AppendEmpty() s.Append("") == s {
	exact s.Append("").Ext(s, s.data.AppendNil())
}

@simp
theorem (s String) EmptyAppend() String.Append("", s) == s { rfl }

theorem (s String) AppendAssoc(t, r String) s.Append(t).Append(r) == s.Append(t.Append(r)) {
	exact s.Append(t).Append(r).Ext(s.Append(t.Append(r)), s.data.AppendAssoc(t.data, r.data))
}

@simp
theorem LengthEmpty() String.Length("") == 0 { rfl }

theorem Example() "ab".Append("c") == "abc" { rfl }
