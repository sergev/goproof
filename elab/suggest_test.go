package elab

import "testing"

func TestEditDistance(t *testing.T) {
	tests := []struct {
		a, b string
		want int
	}{
		{"", "", 0},
		{"abc", "abc", 0},
		{"abc", "abd", 1},
		{"abc", "ab", 1},
		{"abc", "bac", 1}, // transposition
		{"lenght", "length", 1},
		{"kitten", "sitting", 3},
		{"αβγ", "αγβ", 1},
	}
	for _, tt := range tests {
		if got := editDistance(tt.a, tt.b); got != tt.want {
			t.Errorf("editDistance(%q, %q) = %d, want %d", tt.a, tt.b, got, tt.want)
		}
	}
}

func TestSuggest(t *testing.T) {
	cands := []string{"Length", "Append", "x", "double", "Reverse"}
	for _, tt := range []struct{ name, want string }{
		{"Lenght", "Length"},
		{"dubble", "double"},
		{"y", ""}, // too short
		{"dbl", ""},
		{"Reverse", ""}, // the name itself is not a suggestion
		{"Frobnicate", ""},
		{"ab", ""},
	} {
		if got := suggest(tt.name, cands); got != tt.want {
			t.Errorf("suggest(%q) = %q, want %q", tt.name, got, tt.want)
		}
	}
}
