package syntax

import (
	"encoding/json"
	"os"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// TestVSCodeGrammar checks the TextMate grammar of the VS Code extension:
// it is valid JSON, and its keywords and tactics are those of the parser.
func TestVSCodeGrammar(t *testing.T) {
	src, err := os.ReadFile("../vscode/syntaxes/goproof.tmLanguage.json")
	if err != nil {
		t.Fatal(err)
	}
	var g struct {
		ScopeName  string `json:"scopeName"`
		Repository map[string]struct {
			Match string `json:"match"`
		} `json:"repository"`
	}
	if err := json.Unmarshal(src, &g); err != nil {
		t.Fatalf("invalid JSON: %v", err)
	}
	if g.ScopeName != "source.goproof" {
		t.Errorf("scope %q", g.ScopeName)
	}
	// simp? is matched by a suffix after simp.
	const suffix = `(?:(?<=simp)\?)?`
	words := func(rule string) []string {
		m := regexp.MustCompile(`^\\b\(([a-zA-Z|]+)\)\\b$`).FindStringSubmatch(strings.TrimSuffix(g.Repository[rule].Match, suffix))
		if m == nil {
			t.Fatalf("rule %s: match %q is not a list of words", rule, g.Repository[rule].Match)
		}
		return strings.Split(m[1], "|")
	}
	kws := append(words("keywords"), words("types")...)
	slices.Sort(kws)
	if !slices.Equal(kws, Keywords()) {
		t.Errorf("keywords of the grammar:\n%v\nof the parser:\n%v", kws, Keywords())
	}
	tactics := words("tactics")
	if strings.HasSuffix(g.Repository["tactics"].Match, suffix) {
		tactics = append(tactics, "simp?")
	}
	slices.Sort(tactics)
	if !slices.Equal(tactics, TacticNames) {
		t.Errorf("tactics of the grammar:\n%v\nof the parser:\n%v", tactics, TacticNames)
	}
}
