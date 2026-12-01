package syntax

import (
	"fmt"
	"testing"
)

func TestSkeleton(t *testing.T) {
	same := [][2]string{
		{"x", "𝐱"},
		{"cop", "сор"}, // Latin, Cyrillic
		{"nat", "nаt"}, // Cyrillic а
		{"o", "ο"},     // Greek omicron
		{"l", "1"},
		{"l", "I"},
		{"rn", "m"},
		{"A", "Α"}, // Greek Alpha
		{"Gödel", "Gödel"},
	}
	for _, p := range same {
		if Skeleton(p[0]) != Skeleton(p[1]) {
			t.Errorf("%q and %q: skeletons %q and %q differ", p[0], p[1], Skeleton(p[0]), Skeleton(p[1]))
		}
	}
	differ := [][2]string{{"x", "y"}, {"cat", "cot"}, {"β", "b"}, {"h'", "h''"}}
	for _, p := range differ {
		if Skeleton(p[0]) == Skeleton(p[1]) {
			t.Errorf("%q and %q: same skeleton %q", p[0], p[1], Skeleton(p[0]))
		}
	}
}

func TestMixedScripts(t *testing.T) {
	tests := []struct{ name, want string }{
		{"nat", ""},
		{"лемма", ""},
		{"hα", ""},  // Latin and Greek may mix
		{"fβ'", ""}, //
		{"nаt", "Latin"},
		{"αж", "Greek"},
		{"aαж", "Latin and Greek"},
		{"жₐ", ""}, // subscripts count toward no script
		{"жℕ", ""}, // nor do letterlike and mathematical letters
		{"ж𝐱", ""},
	}
	for _, tt := range tests {
		if got := mixedScripts(tt.name); got != tt.want {
			t.Errorf("%q: got %q, want %q", tt.name, got, tt.want)
		}
	}
}

func TestMixedScriptsWarning(t *testing.T) {
	// Reported once per identifier and file, at the first occurrence.
	_, errs := scanAll("nаt nаt xж", 0)
	want := "[0: warning: identifier nаt mixes Cyrillic with Latin letters 10: warning: identifier xж mixes Cyrillic with Latin letters]"
	if got := fmt.Sprint(errs); got != want {
		t.Errorf("got  %s\nwant %s", got, want)
	}
}
